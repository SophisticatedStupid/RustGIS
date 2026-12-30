//! Native FloodLens flood susceptibility analysis and geoprocessing tools.
//!
//! Brings the FloodLens workflow directly into RustGIS's native analysis engine:
//! - [`inspect_rasters`]: read-only CRS, footprint overlap (Separating Axis Theorem), and
//!   exact grid-alignment compatibility check
//! - [`prepare_rasters`]: align compatible single-band rasters to an explicit reference grid
//! - [`mask_rasters`]: mask aligned rasters to a validated Polygon/MultiPolygon AOI
//! - [`ahp_weights`]: Saaty (1980) Analytic Hierarchy Process pairwise matrix validation,
//!   principal eigenvector weights (power iteration), and consistency ratio (`CR = CI / RI`)
//! - [`weighted_overlay`]: criterion standardization and weighted susceptibility index
//! - [`classify_susceptibility`]: classify continuous susceptibility into UInt8 classes + report table
//!
//! References:
//! - Saaty, T. L. (1980). *The Analytic Hierarchy Process*. McGraw-Hill.

use super::*;
use rustgis_data::loss::{LossCode, LossMessage};
use rustgis_data::raster::{ColorHint, GeoTransform, Raster};

/// Absolute floating-point tolerance for grid, transform, and AHP reciprocity comparisons.
pub const ABSOLUTE_TOLERANCE: f64 = 1e-9;
/// Relative floating-point tolerance for grid, transform, and AHP reciprocity comparisons.
pub const RELATIVE_TOLERANCE: f64 = 1e-12;

/// Saaty Random Index (RI) table for matrix orders n = 1..=10.
const SAATY_RI: [f64; 10] = [0.0, 0.0, 0.58, 0.90, 1.12, 1.24, 1.32, 1.41, 1.45, 1.49];

pub(super) const RESAMPLING_CHOICES: &[&str] = &["Nearest", "Bilinear"];
pub(super) const CONSISTENCY_POLICIES: &[&str] = &["Reject", "Warn"];
pub(super) const STANDARDIZATION_MODES: &[&str] = &["Min-Max Benefit", "Min-Max Cost", "None (Pre-standardized)"];
pub(super) const CLASSIFICATION_METHODS: &[&str] = &["Quantile", "Equal Interval", "Explicit Thresholds"];

fn close(left: f64, right: f64) -> bool {
    (left - right).abs() <= ABSOLUTE_TOLERANCE + RELATIVE_TOLERANCE * left.abs().max(right.abs())
}

fn close_transform(a: GeoTransform, b: GeoTransform) -> bool {
    close(a.origin_x, b.origin_x)
        && close(a.origin_y, b.origin_y)
        && close(a.pixel_width, b.pixel_width)
        && close(a.pixel_height, b.pixel_height)
}

fn same_grid_exact(a: &Raster, b: &Raster) -> bool {
    a.crs == b.crs
        && a.width == b.width
        && a.height == b.height
        && a.transform.is_valid()
        && b.transform.is_valid()
        && close_transform(a.transform, b.transform)
}

fn footprint_corners(r: &Raster) -> [[f64; 2]; 4] {
    let w = f64::from(r.width);
    let h = f64::from(r.height);
    let tl = r.transform.to_world(0.0, 0.0);
    let tr = r.transform.to_world(w, 0.0);
    let br = r.transform.to_world(w, h);
    let bl = r.transform.to_world(0.0, h);
    [[tl.x, tl.y], [tr.x, tr.y], [br.x, br.y], [bl.x, bl.y]]
}

fn project_polygon(polygon: &[[f64; 2]; 4], axis: [f64; 2]) -> (f64, f64) {
    let mut min = f64::INFINITY;
    let mut max = f64::NEG_INFINITY;
    for corner in polygon {
        let value = corner[0] * axis[0] + corner[1] * axis[1];
        min = min.min(value);
        max = max.max(value);
    }
    (min, max)
}

fn polygons_overlap(first: &[[f64; 2]; 4], second: &[[f64; 2]; 4]) -> bool {
    for polygon in [first, second] {
        for index in 0..4 {
            let a = polygon[index];
            let b = polygon[(index + 1) % 4];
            let axis = [-(b[1] - a[1]), b[0] - a[0]];
            if axis[0] == 0.0 && axis[1] == 0.0 {
                continue;
            }
            let (first_min, first_max) = project_polygon(first, axis);
            let (second_min, second_max) = project_polygon(second, axis);
            if first_max < second_min - ABSOLUTE_TOLERANCE || second_max < first_min - ABSOLUTE_TOLERANCE {
                return false;
            }
        }
    }
    true
}

fn parse_single_band(p: &Json, r: &Raster, label: &str) -> Result<usize, String> {
    let bands = zonal_bands(p.get("band").unwrap_or(&Json::Null), r.band_count())?;
    let [band] = bands.as_slice() else {
        return Err(format!("{label}: choose exactly one band"));
    };
    Ok(*band)
}

fn parse_raster_list<'a>(p: &'a Json, key: &str) -> Result<Vec<&'a str>, String> {
    let value = p.get(key).ok_or_else(|| format!("'{key}' requires one or more raster layers"))?;
    crate::layer_list(value)
}

fn require_raster<'a>(inp: &'a dyn Inputs, name: &str, label: &str) -> Result<&'a Raster, String> {
    let raster = inp.raster(name).ok_or_else(|| format!("{label}: raster layer '{name}' was not found"))?.raster;
    raster.require_coordinates_coded()?;
    if !raster.transform.is_valid() {
        return Err(format!("{label}: raster '{name}' has an invalid affine transform"));
    }
    Ok(raster)
}

fn check_grid_budget(width: u32, height: u32) -> Result<usize, String> {
    let w = width as usize;
    let h = height as usize;
    let allowed = crate::rasterops::max_pixels();
    let Some(total) = w.checked_mul(h) else {
        return Err(crate::rasterops::grid_budget_error(w, h, allowed));
    };
    if total > allowed {
        return Err(crate::rasterops::grid_budget_error(w, h, allowed));
    }
    Ok(total)
}

// ---------------------------------------------------------------------------------------------
// 1. Inspect Raster Compatibility
// ---------------------------------------------------------------------------------------------

pub(super) fn inspect_rasters(inp: &dyn Inputs, p: &Json) -> Result<ToolResult, String> {
    let name_a = s(p, "rasterA");
    let name_b = s(p, "rasterB");
    let a = require_raster(inp, name_a, "Raster A")?;
    let b = require_raster(inp, name_b, "Raster B")?;

    let crs_match = a.crs == b.crs;
    let crs_detail = if crs_match {
        format!("Both rasters use {}", a.crs.label())
    } else {
        format!("CRS mismatch: '{}' is {} while '{}' is {}", name_a, a.crs.label(), name_b, b.crs.label())
    };

    let (overlap, overlap_detail) = if !crs_match {
        (None, "Spatial overlap cannot be established because CRS definitions differ".to_string())
    } else {
        let overlaps = polygons_overlap(&footprint_corners(a), &footprint_corners(b));
        (
            Some(overlaps),
            if overlaps {
                "Raster footprints overlap in their shared CRS".to_string()
            } else {
                "Raster footprints do not overlap".to_string()
            },
        )
    };

    let (aligned, align_detail) = if !crs_match {
        (None, "Grid alignment cannot be established because CRS definitions differ".to_string())
    } else if same_grid_exact(a, b) {
        (
            Some(true),
            format!(
                "Exact grid match: {} × {} cells, pixel ({:.6}, {:.6})",
                a.width, a.height, a.transform.pixel_width, a.transform.pixel_height
            ),
        )
    } else {
        (
            Some(false),
            format!(
                "Grid differs: '{}' is {} × {} ({:.6}, {:.6}) vs '{}' is {} × {} ({:.6}, {:.6})",
                name_a,
                a.width,
                a.height,
                a.transform.pixel_width,
                a.transform.pixel_height,
                name_b,
                b.width,
                b.height,
                b.transform.pixel_width,
                b.transform.pixel_height
            ),
        )
    };

    let single_band = a.band_count() == 1 && b.band_count() == 1;
    let band_detail = if single_band {
        "Both rasters are single-band".to_string()
    } else {
        format!("Band counts: '{}' has {}, '{}' has {}", name_a, a.band_count(), name_b, b.band_count())
    };

    let overlay_ready = crs_match && overlap == Some(true) && aligned == Some(true);
    let overlay_detail = if overlay_ready {
        "Rasters are compatible for direct FloodLens weighted overlay".to_string()
    } else {
        "Rasters are not overlay-ready; align compatible rasters with FloodLens: Prepare Rasters first".to_string()
    };

    let mut table = Dataset::new(
        out_name(p, format!("FloodLens_Inspect_{name_a}_{name_b}")),
        GeometryType::None,
        vec![Field::new("check", FieldType::Text), Field::new("status", FieldType::Text), Field::new("detail", FieldType::Text)],
    );
    let status_label = |v: Option<bool>| match v {
        Some(true) => "pass",
        Some(false) => "fail",
        None => "unknown",
    };
    let rows_data = [
        ("crs_match", status_label(Some(crs_match)), crs_detail),
        ("spatial_overlap", status_label(overlap), overlap_detail),
        ("grid_aligned", status_label(aligned), align_detail),
        ("single_band", status_label(Some(single_band)), band_detail),
        ("overlay_ready", status_label(Some(overlay_ready)), overlay_detail),
    ];
    for (check, status, detail) in rows_data {
        table.push_next(None, vec![Value::Text(check.to_string()), Value::Text(status.to_string()), Value::Text(detail)]);
    }

    let summary = format!(
        "FloodLens Inspect Rasters ('{name_a}' vs '{name_b}'): CRS={}, overlap={}, aligned={}, overlay_ready={}",
        status_label(Some(crs_match)),
        status_label(overlap),
        status_label(aligned),
        status_label(Some(overlay_ready)),
    );
    Ok(ToolResult { output: Output::Table(table), messages: vec![summary], losses: Vec::new(), findings: None })
}

// ---------------------------------------------------------------------------------------------
// 2. Prepare Rasters (Align to Explicit Reference Grid)
// ---------------------------------------------------------------------------------------------

fn sample_nearest(source: &Raster, band: usize, column: f64, row: f64) -> Option<f64> {
    let col = (column - 0.5).round();
    let r = (row - 0.5).round();
    if !col.is_finite() || !r.is_finite() {
        return None;
    }
    source.value(band, col as i64, r as i64).map(f64::from)
}

/// Strict 4-neighbor bilinear interpolation: returns `None` (NoData) if any of the 4 neighbors
/// is out-of-bounds or NoData, preserving exact FloodLens NoData boundary safety.
fn sample_bilinear(source: &Raster, band: usize, column: f64, row: f64) -> Option<f64> {
    let col = column - 0.5;
    let r = row - 0.5;
    if !col.is_finite() || !r.is_finite() {
        return None;
    }
    let col0 = col.floor() as i64;
    let row0 = r.floor() as i64;
    let dx = col - col0 as f64;
    let dy = r - row0 as f64;
    let a = f64::from(source.value(band, col0, row0)?);
    let b = f64::from(source.value(band, col0 + 1, row0)?);
    let c = f64::from(source.value(band, col0, row0 + 1)?);
    let d = f64::from(source.value(band, col0 + 1, row0 + 1)?);
    Some(a * (1.0 - dx) * (1.0 - dy) + b * dx * (1.0 - dy) + c * (1.0 - dx) * dy + d * dx * dy)
}

pub(super) fn prepare_rasters(inp: &dyn Inputs, p: &Json) -> Result<ToolResult, String> {
    let ref_name = s(p, "reference");
    let reference = require_raster(inp, ref_name, "Reference Raster")?;
    let input_names = parse_raster_list(p, "inputs")?;
    let resampling = match s(p, "resampling").trim() {
        "" | "Nearest" | "nearest" => "Nearest",
        "Bilinear" | "bilinear" => "Bilinear",
        other => {
            return Err(format!("Unsupported resampling '{other}': choose Nearest or Bilinear"));
        }
    };
    let prefix = s(p, "output").trim();
    let total_cells = check_grid_budget(reference.width, reference.height)?;

    let mut sources = Vec::with_capacity(input_names.len());
    for &name in &input_names {
        let src = require_raster(inp, name, name)?;
        if src.crs != reference.crs {
            return Err(format!(
                "CRS mismatch: '{}' is {} while reference '{}' is {}. Reprojection is not silently performed.",
                name,
                src.crs.label(),
                ref_name,
                reference.crs.label()
            ));
        }
        let band = parse_single_band(p, src, name)?;
        sources.push((name, src, band));
    }

    crate::control::begin(sources.len().saturating_mul(reference.height as usize));
    let mut outputs = Vec::with_capacity(sources.len());
    let mut messages = Vec::new();
    let nodata = crate::rasterops::NODATA;

    for (name, src, band) in sources {
        let mut cells = crate::rasterops::grid::<f32>(reference.width as usize, reference.height as usize)?;
        let mut valid_count: usize = 0;
        let mut nodata_count: usize = 0;
        for row in 0..reference.height {
            crate::control::check()?;
            for col in 0..reference.width {
                let world = reference.transform.to_world(f64::from(col) + 0.5, f64::from(row) + 0.5);
                let (scol, srow) = src.transform.to_pixel(world);
                let sampled =
                    if resampling == "Nearest" { sample_nearest(src, band, scol, srow) } else { sample_bilinear(src, band, scol, srow) };
                match sampled {
                    Some(v) if v.is_finite() => {
                        cells.push(v as f32);
                        valid_count += 1;
                    }
                    _ => {
                        cells.push(nodata);
                        nodata_count += 1;
                    }
                }
            }
            crate::control::advance(1);
        }
        let layer_name = if prefix.is_empty() { format!("{name}_prepared") } else { format!("{prefix}_{name}") };
        let out = crate::rasterops::derive(reference, &layer_name, vec![cells])?;
        let bytes = rustgis_data::raster::geotiff::write(&out, 0).map_err(|e| e.to_string())?;
        messages.push(format!(
            "Prepared '{name}' → '{layer_name}' ({} × {}, {resampling}): {valid_count} valid, {nodata_count} NoData ({total_cells} total)",
            reference.width, reference.height
        ));
        outputs.push(OutputLayer::Raster { file_name: format!("{layer_name}.tif"), name: layer_name, bytes });
    }

    Ok(ToolResult { output: Output::Layers(outputs), messages, losses: Vec::new(), findings: None })
}

// ---------------------------------------------------------------------------------------------
// 3. Mask Rasters by AOI
// ---------------------------------------------------------------------------------------------

pub(super) fn mask_rasters(inp: &dyn Inputs, p: &Json) -> Result<ToolResult, String> {
    let input_names = parse_raster_list(p, "inputs")?;
    let aoi = input(inp, p, "aoi")?;
    if aoi.geometry_type != GeometryType::Polygon {
        return Err("AOI layer must be a Polygon or MultiPolygon layer".into());
    }
    let selected = rows(inp, p, "aoi", aoi);
    let mut polygons = Vec::new();
    let mut unreadable: usize = 0;
    for &row in &selected {
        crate::control::check()?;
        let shape = aoi.features.geometry(row);
        if let Some(Geometry::Polygon(poly)) = shape.as_deref() {
            match crate::rasterops::validated_polygon_parts(poly) {
                Ok(parts) => polygons.extend(parts),
                Err(_) if crate::rasterops::has_a_ring(poly) => unreadable += 1,
                Err(_) => {}
            }
        }
    }
    if polygons.is_empty() {
        return Err("AOI layer contains no valid polygon geometry".into());
    }

    let mut rasters = Vec::with_capacity(input_names.len());
    for &name in &input_names {
        let r = require_raster(inp, name, name)?;
        let band = parse_single_band(p, r, name)?;
        rasters.push((name, r, band));
    }
    let Some((first_name, first, _)) = rasters.first().copied() else {
        return Err("at least one input raster is required".into());
    };
    let _ = check_grid_budget(first.width, first.height)?;
    for &(name, r, _) in rasters.iter().skip(1) {
        if !same_grid_exact(first, r) {
            return Err(format!(
                "Grid mismatch: '{}' does not match '{}' ({} × {}, {}). Run FloodLens: Prepare Rasters first.",
                name,
                first_name,
                first.width,
                first.height,
                first.crs.label()
            ));
        }
    }

    let mut failed_parts = Vec::new();
    let mask = crate::rasterops::polygon_mask_in(first, inp.work_crs(), &polygons, &mut failed_parts)?;
    let Some((cols_range, rows_range, mask_bits)) = mask else {
        return Err("AOI polygon does not intersect the raster grid".into());
    };
    let mask_w = (cols_range.end - cols_range.start) as usize;
    let prefix = s(p, "output").trim();
    let nodata = crate::rasterops::NODATA;

    crate::control::begin(rasters.len().saturating_mul(first.height as usize));
    let mut outputs = Vec::with_capacity(rasters.len());
    let mut messages = Vec::new();

    for (name, r, band) in rasters {
        let mut cells = crate::rasterops::grid::<f32>(r.width as usize, r.height as usize)?;
        let mut inside_valid: usize = 0;
        let mut outside_or_nodata: usize = 0;
        for row in 0..r.height {
            crate::control::check()?;
            let in_row = rows_range.contains(&row);
            let mask_row_offset = if in_row { (row - rows_range.start) as usize * mask_w } else { 0 };
            for col in 0..r.width {
                let inside = in_row
                    && cols_range.contains(&col)
                    && mask_bits.get(mask_row_offset + (col - cols_range.start) as usize).copied().unwrap_or(false);
                if inside {
                    if let Some(v) = r.value(band, i64::from(col), i64::from(row)) {
                        cells.push(v);
                        inside_valid += 1;
                    } else {
                        cells.push(nodata);
                        outside_or_nodata += 1;
                    }
                } else {
                    cells.push(nodata);
                    outside_or_nodata += 1;
                }
            }
            crate::control::advance(1);
        }
        let layer_name = if prefix.is_empty() { format!("{name}_masked") } else { format!("{prefix}_{name}") };
        let out = crate::rasterops::derive(r, &layer_name, vec![cells])?;
        let bytes = rustgis_data::raster::geotiff::write(&out, 0).map_err(|e| e.to_string())?;
        messages
            .push(format!("Masked '{name}' → '{layer_name}': {inside_valid} valid cell(s) inside AOI, {outside_or_nodata} outside/NoData"));
        outputs.push(OutputLayer::Raster { file_name: format!("{layer_name}.tif"), name: layer_name, bytes });
    }

    let mut losses = Vec::new();
    if unreadable > 0 {
        losses.push(LossMessage {
            code: LossCode::DroppedFeature,
            text: format!("{unreadable} AOI feature(s) had invalid polygon geometry and were excluded"),
        });
    }
    if !failed_parts.is_empty() {
        losses.push(LossMessage {
            code: LossCode::DroppedGeometry,
            text: format!(
                "{} AOI polygon part(s) could not be projected onto the raster grid; valid parts were retained",
                failed_parts.len()
            ),
        });
    }

    Ok(ToolResult { output: Output::Layers(outputs), messages, losses, findings: None })
}

// ---------------------------------------------------------------------------------------------
// 4. AHP Weights (Saaty Pairwise Comparison Matrix)
// ---------------------------------------------------------------------------------------------

struct AhpSummary {
    weights: Vec<f64>,
    lambda_max: f64,
    ci: Option<f64>,
    cr: Option<f64>,
    status: &'static str,
    inconsistent: bool,
}

fn parse_matrix_text(text: &str) -> Result<Vec<Vec<f64>>, String> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err("AHP matrix is required".into());
    }
    if trimmed.starts_with('[') {
        let json: Json = serde_json::from_str(trimmed).map_err(|e| format!("AHP matrix JSON is invalid: {e}"))?;
        let rows = json.as_array().ok_or("AHP matrix must be a 2D JSON array of positive numbers")?;
        let mut out = Vec::with_capacity(rows.len());
        for row in rows {
            let cols = row.as_array().ok_or("Every AHP matrix row must be a JSON array")?;
            let mut vals = Vec::with_capacity(cols.len());
            for cell in cols {
                let v = cell.as_f64().ok_or("Every AHP matrix entry must be a finite positive number")?;
                vals.push(v);
            }
            out.push(vals);
        }
        return Ok(out);
    }

    // Semicolon- or newline-separated rows, comma- or whitespace-separated numbers.
    let mut out = Vec::new();
    for line in trimmed.split([';', '\n']) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let mut vals = Vec::new();
        for tok in line.split(|c: char| c == ',' || c.is_whitespace()) {
            let tok = tok.trim();
            if tok.is_empty() {
                continue;
            }
            let v = if let Some((num_s, den_s)) = tok.split_once('/') {
                let n: f64 = num_s.trim().parse().map_err(|_| format!("Invalid AHP matrix fraction '{tok}'"))?;
                let d: f64 = den_s.trim().parse().map_err(|_| format!("Invalid AHP matrix fraction '{tok}'"))?;
                if d == 0.0 {
                    return Err(format!("Division by zero in AHP matrix entry '{tok}'"));
                }
                n / d
            } else {
                tok.parse::<f64>().map_err(|_| format!("Invalid AHP matrix number '{tok}'"))?
            };
            vals.push(v);
        }
        if !vals.is_empty() {
            out.push(vals);
        }
    }
    Ok(out)
}

fn solve_ahp(values: &[Vec<f64>], reject_inconsistent: bool) -> Result<AhpSummary, String> {
    let n = values.len();
    if n == 0 {
        return Err("AHP matrix must be non-empty".into());
    }
    for row in values {
        if row.len() != n {
            return Err("AHP matrix must be square (same number of rows and columns)".into());
        }
        for &v in row {
            if !v.is_finite() || v <= 0.0 {
                return Err("All AHP matrix entries must be positive and finite".into());
            }
        }
    }
    for (i, row_i) in values.iter().enumerate() {
        let diag = row_i.get(i).copied().ok_or("AHP matrix must be square")?;
        if !close(diag, 1.0) {
            return Err(format!("AHP diagonal entry ({i},{i}) must equal 1 within tolerance (found {diag})"));
        }
        for j in (i + 1)..n {
            let a_ij = row_i.get(j).copied().ok_or("AHP matrix must be square")?;
            let a_ji = values.get(j).and_then(|r| r.get(i)).copied().ok_or("AHP matrix must be square")?;
            if !close(a_ij, 1.0 / a_ji) {
                return Err(format!("AHP entries ({i},{j})={a_ij} and ({j},{i})={a_ji} are not reciprocal within tolerance"));
            }
        }
    }

    let mut weights = vec![1.0 / n as f64; n];
    let mut converged = false;
    for _ in 0..10_000 {
        let mut next: Vec<f64> = values.iter().map(|row| row.iter().zip(weights.iter()).map(|(a, w)| a * w).sum()).collect();
        let total: f64 = next.iter().sum();
        if !total.is_finite() || total <= 0.0 {
            return Err("AHP power iteration produced a non-finite or non-positive sum".into());
        }
        for v in &mut next {
            *v /= total;
        }
        let diff: f64 = next.iter().zip(weights.iter()).map(|(a, b)| (a - b).abs()).sum();
        weights = next;
        if diff <= 1e-12 {
            converged = true;
            break;
        }
    }
    if !converged {
        return Err("AHP power iteration did not converge within 10,000 iterations".into());
    }

    let mut lambda_sum = 0.0;
    for (row, &wi) in values.iter().zip(weights.iter()) {
        let aw: f64 = row.iter().zip(weights.iter()).map(|(a, w)| a * w).sum();
        lambda_sum += aw / wi;
    }
    let lambda_max = lambda_sum / n as f64;

    let (ci, cr, status, inconsistent) = if n == 1 {
        (Some(0.0), None, "undefined_one_criterion", false)
    } else if let Some(&ri) = SAATY_RI.get(n - 1) {
        let ci = (lambda_max - n as f64) / (n as f64 - 1.0);
        if ri == 0.0 {
            (Some(ci), None, "undefined_random_index_zero", false)
        } else {
            let cr = ci / ri;
            let inc = cr >= 0.10;
            (Some(ci), Some(cr), if inc { "inconsistent" } else { "pass" }, inc)
        }
    } else {
        (None, None, "undefined_random_index_unavailable", false)
    };

    if inconsistent && reject_inconsistent {
        return Err(format!(
            "AHP matrix consistency ratio CR = {:.4} exceeds the 0.10 screening threshold (set Consistency Policy to Warn to proceed anyway)",
            cr.unwrap_or(f64::NAN)
        ));
    }

    Ok(AhpSummary { weights, lambda_max, ci, cr, status, inconsistent })
}

fn parse_name_list(text: &str) -> Vec<String> {
    text.split([';', ',']).map(str::trim).filter(|s| !s.is_empty()).map(str::to_string).collect()
}

pub(super) fn ahp_weights(_inp: &dyn Inputs, p: &Json) -> Result<ToolResult, String> {
    let criteria = parse_name_list(s(p, "criteria"));
    if criteria.is_empty() {
        return Err("Provide one or more criterion names separated by commas or semicolons".into());
    }
    let matrix = parse_matrix_text(s(p, "matrix"))?;
    if matrix.len() != criteria.len() {
        return Err(format!("Criteria count ({}) does not match AHP matrix dimension ({})", criteria.len(), matrix.len()));
    }
    let reject = !s(p, "consistencyPolicy").trim().eq_ignore_ascii_case("Warn");
    let summary = solve_ahp(&matrix, reject)?;

    let mut table = Dataset::new(
        out_name(p, "FloodLens_AHP_Weights".to_string()),
        GeometryType::None,
        vec![
            Field::new("position", FieldType::Integer),
            Field::new("criterion", FieldType::Text),
            Field::new("weight", FieldType::Double),
            Field::new("lambda_max", FieldType::Double),
            Field::new("ci", FieldType::Double),
            Field::new("cr", FieldType::Double),
            Field::new("consistency_status", FieldType::Text),
        ],
    );
    for (idx, (name, &w)) in criteria.iter().zip(summary.weights.iter()).enumerate() {
        table.push_next(
            None,
            vec![
                Value::Int(idx as i64),
                Value::Text(name.clone()),
                Value::Float(w),
                Value::Float(summary.lambda_max),
                summary.ci.map(Value::Float).unwrap_or(Value::Null),
                summary.cr.map(Value::Float).unwrap_or(Value::Null),
                Value::Text(summary.status.to_string()),
            ],
        );
    }

    let mut messages = vec![format!(
        "FloodLens AHP ({} criteria): lambda_max = {:.6}, CI = {}, CR = {}, status = {}",
        criteria.len(),
        summary.lambda_max,
        summary.ci.map(|v| format!("{v:.6}")).unwrap_or_else(|| "n/a".into()),
        summary.cr.map(|v| format!("{v:.6}")).unwrap_or_else(|| "n/a".into()),
        summary.status
    )];
    if summary.inconsistent {
        messages.push("Warning: AHP consistency ratio CR >= 0.10 (proceeded under Warn policy)".into());
    }

    Ok(ToolResult { output: Output::Table(table), messages, losses: Vec::new(), findings: None })
}

// ---------------------------------------------------------------------------------------------
// 5. Weighted Overlay (Flood Susceptibility Index)
// ---------------------------------------------------------------------------------------------

enum Standardization {
    None,
    MinMax { min: f64, max: f64, reverse: bool, clamp: bool },
    Categorical { table: Vec<(f64, f64)> },
}

fn standardize_value(value: f64, rule: &Standardization) -> Result<f64, String> {
    if !value.is_finite() {
        return Err("raw value is not finite".into());
    }
    match rule {
        Standardization::None => Ok(value),
        Standardization::MinMax { min, max, reverse, clamp } => {
            if !*clamp && (value < *min || value > *max) {
                return Err(format!("raw value {value} is outside declared [{min}, {max}] range"));
            }
            let span = max - min;
            let norm = if span == 0.0 { 0.5 } else { ((value - min) / span).clamp(0.0, 1.0) };
            Ok(if *reverse { 1.0 - norm } else { norm })
        }
        Standardization::Categorical { table } => table
            .iter()
            .find(|(raw, _)| *raw == value)
            .map(|(_, score)| *score)
            .ok_or_else(|| format!("no categorical score defined for raw value {value}")),
    }
}

fn parse_weights_text(text: &str, expected: usize) -> Result<Vec<f64>, String> {
    let mut weights = Vec::new();
    for tok in text.split([',', ';', ' ', '\t', '\n']) {
        let tok = tok.trim();
        if tok.is_empty() {
            continue;
        }
        let v: f64 = tok.parse().map_err(|_| format!("Invalid weight '{tok}': weights must be numeric"))?;
        if !v.is_finite() || v <= 0.0 {
            return Err("All weights must be positive and finite".into());
        }
        weights.push(v);
    }
    if weights.len() != expected {
        return Err(format!("Weight count ({}) must match input raster count ({expected})", weights.len()));
    }
    let sum: f64 = weights.iter().sum();
    if !close(sum, 1.0) {
        return Err(format!("Weights must sum to 1.0 within tolerance (current sum is {sum:.6})"));
    }
    Ok(weights)
}

fn parse_standardization_rules(text: &str, rasters: &[(&str, &Raster, usize)], uniform_mode: &str) -> Result<Vec<Standardization>, String> {
    let trimmed = text.trim();
    if !trimmed.is_empty() {
        let json: Json = serde_json::from_str(trimmed).map_err(|e| format!("standardizationRules JSON is invalid: {e}"))?;
        let arr = json.as_array().ok_or("standardizationRules must be a JSON array with one entry per input raster")?;
        if arr.len() != rasters.len() {
            return Err(format!("standardizationRules length ({}) must match input raster count ({})", arr.len(), rasters.len()));
        }
        let mut out = Vec::with_capacity(arr.len());
        for (idx, item) in arr.iter().enumerate() {
            let method = item.get("method").and_then(Json::as_str).unwrap_or("min_max");
            match method {
                "none" => out.push(Standardization::None),
                "min_max" => {
                    let min =
                        item.get("min").and_then(Json::as_f64).ok_or_else(|| format!("Rule {idx}: min_max requires numeric 'min'"))?;
                    let max =
                        item.get("max").and_then(Json::as_f64).ok_or_else(|| format!("Rule {idx}: min_max requires numeric 'max'"))?;
                    if !min.is_finite() || !max.is_finite() || max <= min {
                        return Err(format!("Rule {idx}: min_max requires finite min < max"));
                    }
                    let reverse = item.get("reverse").and_then(Json::as_bool).unwrap_or(false);
                    let clamp = item.get("clamp").and_then(Json::as_bool).unwrap_or(true);
                    out.push(Standardization::MinMax { min, max, reverse, clamp });
                }
                "categorical" => {
                    let entries = item
                        .get("table")
                        .and_then(Json::as_array)
                        .ok_or_else(|| format!("Rule {idx}: categorical requires a 'table' array"))?;
                    let mut table = Vec::with_capacity(entries.len());
                    for entry in entries {
                        let raw = entry
                            .get("raw")
                            .and_then(Json::as_f64)
                            .ok_or_else(|| format!("Rule {idx}: categorical entry requires numeric 'raw'"))?;
                        let score = entry
                            .get("score")
                            .and_then(Json::as_f64)
                            .ok_or_else(|| format!("Rule {idx}: categorical entry requires numeric 'score'"))?;
                        if !raw.is_finite() || !score.is_finite() {
                            return Err(format!("Rule {idx}: categorical entries must be finite"));
                        }
                        table.push((raw, score));
                    }
                    out.push(Standardization::Categorical { table });
                }
                other => {
                    return Err(format!("Rule {idx}: unsupported standardization method '{other}' (use min_max, categorical, or none)"));
                }
            }
        }
        return Ok(out);
    }

    let mut out = Vec::with_capacity(rasters.len());
    for &(name, r, band) in rasters {
        match uniform_mode {
            "None (Pre-standardized)" => out.push(Standardization::None),
            "Min-Max Benefit" | "Min-Max Cost" => {
                let mut min = f64::INFINITY;
                let mut max = f64::NEG_INFINITY;
                for row in 0..r.height {
                    for col in 0..r.width {
                        if let Some(v) = r.value(band, i64::from(col), i64::from(row)) {
                            let fv = f64::from(v);
                            min = min.min(fv);
                            max = max.max(fv);
                        }
                    }
                }
                if !min.is_finite() || !max.is_finite() {
                    return Err(format!("Input raster '{name}' has no valid cells"));
                }
                out.push(Standardization::MinMax { min, max, reverse: uniform_mode == "Min-Max Cost", clamp: true });
            }
            other => {
                return Err(format!(
                    "Unsupported standardization '{other}': choose Min-Max Benefit, Min-Max Cost, or None (Pre-standardized)"
                ));
            }
        }
    }
    Ok(out)
}

pub(super) fn weighted_overlay(inp: &dyn Inputs, p: &Json) -> Result<ToolResult, String> {
    let input_names = parse_raster_list(p, "inputs")?;
    let mut rasters = Vec::with_capacity(input_names.len());
    for &name in &input_names {
        let r = require_raster(inp, name, name)?;
        let band = parse_single_band(p, r, name)?;
        rasters.push((name, r, band));
    }
    let Some((first_name, first, _)) = rasters.first().copied() else {
        return Err("at least one input raster is required".into());
    };
    let _ = check_grid_budget(first.width, first.height)?;
    for &(name, r, _) in rasters.iter().skip(1) {
        if !same_grid_exact(first, r) {
            return Err(format!(
                "Grid mismatch: '{}' does not match '{}' ({} × {}, {}). Run FloodLens: Prepare Rasters first.",
                name,
                first_name,
                first.width,
                first.height,
                first.crs.label()
            ));
        }
    }

    let matrix_text = s(p, "matrix").trim();
    let weights_text = s(p, "weights").trim();
    let (weights, ahp_note) = if !matrix_text.is_empty() {
        let matrix = parse_matrix_text(matrix_text)?;
        if matrix.len() != rasters.len() {
            return Err(format!("AHP matrix dimension ({}) must match input raster count ({})", matrix.len(), rasters.len()));
        }
        let reject = !s(p, "consistencyPolicy").trim().eq_ignore_ascii_case("Warn");
        let ahp = solve_ahp(&matrix, reject)?;
        let note = Some(format!(
            "AHP weights computed (lambda_max={:.5}, CR={}, status={})",
            ahp.lambda_max,
            ahp.cr.map(|v| format!("{v:.5}")).unwrap_or_else(|| "n/a".into()),
            ahp.status
        ));
        (ahp.weights, note)
    } else if !weights_text.is_empty() {
        (parse_weights_text(weights_text, rasters.len())?, None)
    } else {
        let equal = 1.0 / rasters.len() as f64;
        (vec![equal; rasters.len()], Some(format!("No weights or AHP matrix supplied; used equal weights ({equal:.4} each)")))
    };

    let mode = match s(p, "standardization").trim() {
        "" => "Min-Max Benefit",
        other => other,
    };
    let rules = parse_standardization_rules(s(p, "standardizationRules"), &rasters, mode)?;

    crate::control::begin(first.height as usize);
    let mut cells = crate::rasterops::grid::<f32>(first.width as usize, first.height as usize)?;
    let nodata = crate::rasterops::NODATA;
    let mut valid_count: usize = 0;
    let mut nodata_count: usize = 0;
    let mut out_min = f64::INFINITY;
    let mut out_max = f64::NEG_INFINITY;

    for row in 0..first.height {
        crate::control::check()?;
        for col in 0..first.width {
            let mut sum = 0.0;
            let mut any_nodata = false;
            for ((&(name, r, band), &w), rule) in rasters.iter().zip(weights.iter()).zip(rules.iter()) {
                match r.value(band, i64::from(col), i64::from(row)) {
                    Some(raw) => {
                        let std_val =
                            standardize_value(f64::from(raw), rule).map_err(|e| format!("Raster '{name}' at ({col},{row}): {e}"))?;
                        sum += w * std_val;
                    }
                    None => {
                        any_nodata = true;
                        break;
                    }
                }
            }
            if any_nodata || !sum.is_finite() {
                cells.push(nodata);
                nodata_count += 1;
            } else {
                out_min = out_min.min(sum);
                out_max = out_max.max(sum);
                cells.push(sum as f32);
                valid_count += 1;
            }
        }
        crate::control::advance(1);
    }

    if valid_count == 0 {
        return Err("Weighted overlay produced zero valid cells (all cells had NoData in at least one input)".into());
    }

    let layer_name = out_name(p, "FloodLens_Susceptibility".to_string());
    let out = crate::rasterops::derive(first, &layer_name, vec![cells])?;
    let bytes = rustgis_data::raster::geotiff::write(&out, 0).map_err(|e| e.to_string())?;

    let mut messages = vec![format!(
        "FloodLens Weighted Overlay → '{layer_name}' ({} × {}, {} factors): {valid_count} valid, {nodata_count} NoData, range [{out_min:.4}, {out_max:.4}]",
        first.width,
        first.height,
        rasters.len()
    )];
    if let Some(note) = ahp_note {
        messages.push(note);
    }

    Ok(ToolResult {
        output: Output::Layers(vec![OutputLayer::Raster { file_name: format!("{layer_name}.tif"), name: layer_name, bytes }]),
        messages,
        losses: Vec::new(),
        findings: None,
    })
}

// ---------------------------------------------------------------------------------------------
// 6. Classify Susceptibility (UInt8 Classified Raster + Summary Report Table)
// ---------------------------------------------------------------------------------------------

struct Classification {
    minimum: f64,
    maximum: f64,
    thresholds: Vec<f64>,
    class_count: usize,
}

fn class_for_value(value: f64, thresholds: &[f64]) -> usize {
    thresholds.iter().take_while(|threshold| value >= **threshold).count() + 1
}

fn default_class_labels(count: usize) -> Vec<String> {
    if count == 5 {
        vec!["Very Low".into(), "Low".into(), "Moderate".into(), "High".into(), "Very High".into()]
    } else {
        (1..=count).map(|i| format!("Class {i}")).collect()
    }
}

pub(super) fn classify_susceptibility(inp: &dyn Inputs, p: &Json) -> Result<ToolResult, String> {
    let name = s(p, "input");
    let r = require_raster(inp, name, "Susceptibility Raster")?;
    let band = parse_single_band(p, r, name)?;
    let _ = check_grid_budget(r.width, r.height)?;

    let method = match s(p, "method").trim() {
        "" | "Quantile" | "quantile" => "Quantile",
        "Equal Interval" | "equal_interval" => "Equal Interval",
        "Explicit Thresholds" | "explicit_thresholds" => "Explicit Thresholds",
        other => {
            return Err(format!("Unsupported classification method '{other}': choose Quantile, Equal Interval, or Explicit Thresholds"));
        }
    };

    crate::control::begin(r.height as usize * 2);
    let mut valid_values = Vec::new();
    for row in 0..r.height {
        crate::control::check()?;
        for col in 0..r.width {
            if let Some(v) = r.value(band, i64::from(col), i64::from(row)) {
                valid_values.push(f64::from(v));
            }
        }
        crate::control::advance(1);
    }
    if valid_values.is_empty() {
        return Err(format!("Raster '{name}' has no valid finite values to classify"));
    }

    let minimum = valid_values.iter().copied().fold(f64::INFINITY, f64::min);
    let maximum = valid_values.iter().copied().fold(f64::NEG_INFINITY, f64::max);

    let classification = match method {
        "Equal Interval" => {
            let requested = num(p, "classes").map(|v| v.round() as usize).unwrap_or(5);
            if requested == 0 || requested > 254 {
                return Err("classes must be between 1 and 254 for UInt8 class output (0 = NoData)".into());
            }
            if minimum == maximum {
                Classification { minimum, maximum, thresholds: Vec::new(), class_count: 1 }
            } else {
                let width = (maximum - minimum) / requested as f64;
                Classification {
                    minimum,
                    maximum,
                    thresholds: (1..requested).map(|i| minimum + width * i as f64).collect(),
                    class_count: requested,
                }
            }
        }
        "Quantile" => {
            let requested = num(p, "classes").map(|v| v.round() as usize).unwrap_or(5);
            if requested == 0 || requested > 254 {
                return Err("classes must be between 1 and 254 for UInt8 class output (0 = NoData)".into());
            }
            valid_values.sort_by(f64::total_cmp);
            let mut thresholds = Vec::new();
            for i in 1..requested {
                let rank = ((i as f64 * valid_values.len() as f64) / requested as f64).ceil() as usize;
                let idx = rank.saturating_sub(1).min(valid_values.len().saturating_sub(1));
                if let Some(&selected) = valid_values.get(idx)
                    && thresholds.last().copied() != Some(selected)
                {
                    thresholds.push(selected);
                }
            }
            Classification { minimum, maximum, class_count: thresholds.len() + 1, thresholds }
        }
        "Explicit Thresholds" => {
            let raw = s(p, "thresholds").trim();
            if raw.is_empty() {
                return Err("Explicit Thresholds requires comma-separated threshold values".into());
            }
            let mut thresholds = Vec::new();
            for tok in raw.split([',', ';']) {
                let tok = tok.trim();
                if tok.is_empty() {
                    continue;
                }
                let v: f64 = tok.parse().map_err(|_| format!("Invalid threshold '{tok}': thresholds must be numeric"))?;
                if !v.is_finite() || thresholds.last().is_some_and(|prev: &f64| v <= *prev) || v <= minimum || v >= maximum {
                    return Err(format!(
                        "Thresholds must be finite, strictly increasing, and strictly inside observed range ({minimum:.4}, {maximum:.4})"
                    ));
                }
                thresholds.push(v);
            }
            if thresholds.len() + 1 > 254 {
                return Err("At most 253 thresholds (254 classes) are supported for UInt8 output".into());
            }
            Classification { minimum, maximum, class_count: thresholds.len() + 1, thresholds }
        }
        _ => return Err("Unsupported classification method".into()),
    };

    let labels_text = s(p, "labels").trim();
    let labels = if labels_text.is_empty() {
        default_class_labels(classification.class_count)
    } else {
        let parsed = parse_name_list(labels_text);
        if parsed.len() != classification.class_count {
            return Err(format!("Label count ({}) must match generated class count ({})", parsed.len(), classification.class_count));
        }
        parsed
    };

    let mut cells = crate::rasterops::grid::<f32>(r.width as usize, r.height as usize)?;
    let mut counts = vec![0u64; classification.class_count];
    let mut nodata_count: u64 = 0;

    for row in 0..r.height {
        crate::control::check()?;
        for col in 0..r.width {
            match r.value(band, i64::from(col), i64::from(row)) {
                Some(v) => {
                    let cls = class_for_value(f64::from(v), &classification.thresholds);
                    if let Some(slot) = counts.get_mut(cls - 1) {
                        *slot += 1;
                    }
                    cells.push(cls as f32);
                }
                None => {
                    cells.push(0.0);
                    nodata_count += 1;
                }
            }
        }
        crate::control::advance(1);
    }

    let layer_name = out_name(p, format!("{name}_classified"));
    let out_raster = Raster::new(&layer_name, r.width, r.height, vec![cells], r.transform, r.crs, Some(0.0), ColorHint::Gray, "UInt8")
        .map_err(|e| e.to_string())?;
    let bytes = rustgis_data::raster::geotiff::write(&out_raster, 0).map_err(|e| e.to_string())?;

    let valid_total = valid_values.len() as f64;
    let mut summary_table = Dataset::new(
        format!("{layer_name}_report"),
        GeometryType::None,
        vec![
            Field::new("class_id", FieldType::Integer),
            Field::new("label", FieldType::Text),
            Field::new("lower_bound", FieldType::Double),
            Field::new("upper_bound", FieldType::Double),
            Field::new("cell_count", FieldType::Integer),
            Field::new("percent_valid", FieldType::Double),
        ],
    );
    for (idx, (label, &count)) in labels.iter().zip(counts.iter()).enumerate() {
        let lower = if idx == 0 {
            classification.minimum
        } else {
            classification.thresholds.get(idx - 1).copied().unwrap_or(classification.minimum)
        };
        let upper = classification.thresholds.get(idx).copied().unwrap_or(classification.maximum);
        let pct = (count as f64 / valid_total) * 100.0;
        summary_table.push_next(
            None,
            vec![
                Value::Int((idx + 1) as i64),
                Value::Text(label.clone()),
                Value::Float(lower),
                Value::Float(upper),
                Value::Int(count as i64),
                Value::Float(pct),
            ],
        );
    }

    let messages = vec![format!(
        "FloodLens Classify Susceptibility ('{name}' → '{layer_name}'): {method}, {} classes, {} valid cells, {nodata_count} NoData",
        classification.class_count,
        valid_values.len()
    )];

    Ok(ToolResult {
        output: Output::Layers(vec![
            OutputLayer::Raster { file_name: format!("{layer_name}.tif"), name: layer_name, bytes },
            OutputLayer::Table(summary_table),
        ]),
        messages,
        losses: Vec::new(),
        findings: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rustgis_data::raster::{ColorHint, GeoTransform};
    use serde_json::json;

    struct MemInputs {
        rasters: HashMap<String, Raster>,
        datasets: HashMap<String, Dataset>,
    }

    impl Inputs for MemInputs {
        fn dataset(&self, layer: &str) -> Option<&Dataset> {
            self.datasets.get(layer)
        }
        fn selection(&self, _layer: &str) -> &[usize] {
            &[]
        }
        fn raster(&self, layer: &str) -> Option<crate::RasterInput<'_>> {
            self.rasters.get(layer).map(|raster| crate::RasterInput { raster, path: None, embedded: None, header_only: false })
        }
        fn is_raster(&self, layer: &str) -> bool {
            self.rasters.contains_key(layer)
        }
    }

    fn make_raster(name: &str, w: u32, h: u32, data: Vec<f32>, crs: Crs, gt: GeoTransform) -> Raster {
        Raster::new(name, w, h, vec![data], gt, crs, Some(f64::from(crate::rasterops::NODATA)), ColorHint::Gray, "Float32")
            .expect("valid test raster")
    }

    #[test]
    fn ahp_weights_validates_and_computes_consistent_matrix() {
        let inp = MemInputs { rasters: HashMap::new(), datasets: HashMap::new() };
        let res = ahp_weights(
            &inp,
            &json!({
                "criteria": "Elevation, Slope, Rainfall",
                "matrix": "1, 3, 5; 1/3, 1, 3; 1/5, 1/3, 1",
                "consistencyPolicy": "Reject"
            }),
        )
        .expect("consistent AHP matrix succeeds");
        let Output::Table(table) = res.output else { panic!("expected table") };
        assert_eq!(table.features.len(), 3);
    }

    #[test]
    fn ahp_weights_rejects_inconsistent_matrix_under_reject_policy() {
        let inp = MemInputs { rasters: HashMap::new(), datasets: HashMap::new() };
        let err = ahp_weights(
            &inp,
            &json!({
                "criteria": "A, B, C",
                "matrix": "1, 9, 1/9; 1/9, 1, 9; 9, 1/9, 1",
                "consistencyPolicy": "Reject"
            }),
        )
        .expect_err("inconsistent matrix must be rejected");
        assert!(err.contains("CR"), "unexpected error: {err}");
    }

    #[test]
    fn inspect_and_weighted_overlay_and_classify_end_to_end() {
        let gt = GeoTransform { origin_x: 0.0, origin_y: 4.0, pixel_width: 1.0, pixel_height: -1.0 };
        let r1 = make_raster("elev", 2, 2, vec![10.0, 20.0, 30.0, 40.0], Crs::Epsg(3857), gt);
        let r2 = make_raster("rain", 2, 2, vec![100.0, 200.0, 300.0, 400.0], Crs::Epsg(3857), gt);
        let mut rasters = HashMap::new();
        rasters.insert("elev".into(), r1);
        rasters.insert("rain".into(), r2);
        let inp = MemInputs { rasters, datasets: HashMap::new() };

        let inspected = inspect_rasters(&inp, &json!({ "rasterA": "elev", "rasterB": "rain" })).expect("inspect succeeds");
        assert!(inspected.messages[0].contains("overlay_ready=pass"));

        let overlay = weighted_overlay(
            &inp,
            &json!({
                "inputs": "elev; rain",
                "weights": "0.6, 0.4",
                "standardization": "Min-Max Benefit",
                "output": "suscept"
            }),
        )
        .expect("overlay succeeds");
        let Output::Layers(layers) = overlay.output else { panic!("expected raster layer") };
        let OutputLayer::Raster { bytes, .. } = &layers[0] else { panic!("expected raster") };
        let suscept = rustgis_data::raster::read_bytes("suscept.tif", bytes).expect("readable geotiff");

        let mut rasters2 = HashMap::new();
        rasters2.insert("suscept".into(), suscept);
        let inp2 = MemInputs { rasters: rasters2, datasets: HashMap::new() };
        let classified = classify_susceptibility(
            &inp2,
            &json!({
                "input": "suscept",
                "method": "Equal Interval",
                "classes": 2,
                "labels": "Low, High"
            }),
        )
        .expect("classify succeeds");
        let Output::Layers(out_layers) = classified.output else { panic!("expected layers") };
        assert_eq!(out_layers.len(), 2);
    }

    #[test]
    fn bilinear_prepare_preserves_nodata_strictly() {
        let gt = GeoTransform { origin_x: 0.0, origin_y: 2.0, pixel_width: 1.0, pixel_height: -1.0 };
        let r = make_raster("src", 2, 2, vec![10.0, crate::rasterops::NODATA, 30.0, 40.0], Crs::Epsg(3857), gt);
        // Midpoint between all 4 cells touches the NoData cell, so strict bilinear returns None.
        assert_eq!(sample_bilinear(&r, 0, 1.0, 1.0), None);
    }

    #[test]
    fn prepare_rasters_aligns_and_refuses_crs_mismatch() {
        let ref_gt = GeoTransform { origin_x: 0.0, origin_y: 2.0, pixel_width: 1.0, pixel_height: -1.0 };
        let src_gt = GeoTransform { origin_x: 0.0, origin_y: 2.0, pixel_width: 2.0, pixel_height: -2.0 };
        let ref_r = make_raster("ref", 2, 2, vec![1.0, 2.0, 3.0, 4.0], Crs::Epsg(3857), ref_gt);
        let src_r = make_raster("src", 1, 1, vec![42.0], Crs::Epsg(3857), src_gt);
        let wrong_crs = make_raster("wrong", 2, 2, vec![1.0, 2.0, 3.0, 4.0], Crs::LonLat, ref_gt);
        let mut rasters = HashMap::new();
        rasters.insert("ref".into(), ref_r);
        rasters.insert("src".into(), src_r);
        rasters.insert("wrong".into(), wrong_crs);
        let inp = MemInputs { rasters, datasets: HashMap::new() };

        let res = prepare_rasters(&inp, &json!({ "reference": "ref", "inputs": "src", "resampling": "Nearest" }))
            .expect("nearest align succeeds");
        assert!(res.losses.is_empty());
        let Output::Layers(layers) = res.output else { panic!("expected raster layer") };
        let OutputLayer::Raster { bytes, .. } = &layers[0] else { panic!("expected raster") };
        let out = rustgis_data::raster::read_bytes("src_prepared.tif", bytes).expect("readable geotiff");
        assert_eq!((out.width, out.height), (2, 2));
        assert_eq!(out.value(0, 0, 0), Some(42.0));

        let err = prepare_rasters(&inp, &json!({ "reference": "ref", "inputs": "wrong" })).expect_err("CRS mismatch must be refused");
        assert!(err.contains("CRS mismatch"), "unexpected error: {err}");
    }

    #[test]
    fn mask_rasters_masks_outside_aoi_and_reports_no_losses_on_clean_input() {
        let gt = GeoTransform { origin_x: 0.0, origin_y: 2.0, pixel_width: 1.0, pixel_height: -1.0 };
        let r = make_raster("elev", 2, 2, vec![10.0, 20.0, 30.0, 40.0], Crs::LonLat, gt);
        let mut aoi = Dataset::new("aoi", GeometryType::Polygon, Vec::new());
        // Covers only the left half (col 0: x in [0, 1], y in [0, 2]).
        let ring = vec![Coord::new(0.0, 0.0), Coord::new(1.0, 0.0), Coord::new(1.0, 2.0), Coord::new(0.0, 2.0), Coord::new(0.0, 0.0)];
        aoi.push_next(Some(Geometry::Polygon(vec![vec![ring]])), Vec::new());
        let mut rasters = HashMap::new();
        rasters.insert("elev".into(), r);
        let mut datasets = HashMap::new();
        datasets.insert("aoi".into(), aoi);
        let inp = MemInputs { rasters, datasets };

        let res = mask_rasters(&inp, &json!({ "inputs": "elev", "aoi": "aoi" })).expect("mask succeeds");
        assert!(res.losses.is_empty());
        let Output::Layers(layers) = res.output else { panic!("expected raster layer") };
        let OutputLayer::Raster { bytes, .. } = &layers[0] else { panic!("expected raster") };
        let masked = rustgis_data::raster::read_bytes("elev_masked.tif", bytes).expect("readable geotiff");
        assert_eq!(masked.value(0, 0, 0), Some(10.0));
        assert_eq!(masked.value(0, 0, 1), Some(30.0));
        assert_eq!(masked.value(0, 1, 0), None);
        assert_eq!(masked.value(0, 1, 1), None);
    }

    #[test]
    fn ahp_warn_policy_and_reciprocity_and_inline_overlay_work() {
        let inp = MemInputs { rasters: HashMap::new(), datasets: HashMap::new() };
        let warned = ahp_weights(
            &inp,
            &json!({
                "criteria": "A, B, C",
                "matrix": "1, 9, 1/9; 1/9, 1, 9; 9, 1/9, 1",
                "consistencyPolicy": "Warn"
            }),
        )
        .expect("warn policy allows inconsistent matrix");
        assert!(warned.messages.iter().any(|m| m.contains("Warning")));

        let bad_recip = ahp_weights(
            &inp,
            &json!({
                "criteria": "A, B",
                "matrix": "1, 3; 2, 1"
            }),
        )
        .expect_err("non-reciprocal matrix must fail");
        assert!(bad_recip.contains("reciprocal"));

        // Inline AHP + categorical standardization + strict NoData propagation.
        let gt = GeoTransform { origin_x: 0.0, origin_y: 2.0, pixel_width: 1.0, pixel_height: -1.0 };
        let f1 = make_raster("f1", 2, 1, vec![1.0, 2.0], Crs::Epsg(3857), gt);
        let f2 = make_raster("f2", 2, 1, vec![10.0, crate::rasterops::NODATA], Crs::Epsg(3857), gt);
        let mut rasters = HashMap::new();
        rasters.insert("f1".into(), f1);
        rasters.insert("f2".into(), f2);
        let inp2 = MemInputs { rasters, datasets: HashMap::new() };
        let res = weighted_overlay(
            &inp2,
            &json!({
                "inputs": "f1; f2",
                "matrix": "1, 3; 1/3, 1",
                "standardizationRules": r#"[{"method":"categorical","table":[{"raw":1,"score":0.2},{"raw":2,"score":0.8}]},{"method":"min_max","min":0,"max":20,"reverse":false,"clamp":true}]"#
            }),
        )
        .expect("inline AHP overlay succeeds");
        let Output::Layers(layers) = res.output else { panic!("expected raster") };
        let OutputLayer::Raster { bytes, .. } = &layers[0] else { panic!("expected raster") };
        let out = rustgis_data::raster::read_bytes("out.tif", bytes).expect("readable geotiff");
        // w = [0.75, 0.25]; cell (0,0) = 0.75*0.2 + 0.25*0.5 = 0.275; cell (1,0) = NoData.
        let v0 = out.value(0, 0, 0).expect("valid cell");
        assert!((f64::from(v0) - 0.275).abs() < 1e-5, "got {v0}");
        assert_eq!(out.value(0, 1, 0), None);
    }

    #[test]
    fn classify_explicit_thresholds_validates_bounds() {
        let gt = GeoTransform { origin_x: 0.0, origin_y: 2.0, pixel_width: 1.0, pixel_height: -1.0 };
        let r = make_raster("s", 2, 2, vec![0.1, 0.4, 0.7, 0.9], Crs::Epsg(3857), gt);
        let mut rasters = HashMap::new();
        rasters.insert("s".into(), r);
        let inp = MemInputs { rasters, datasets: HashMap::new() };

        let ok = classify_susceptibility(&inp, &json!({ "input": "s", "method": "Explicit Thresholds", "thresholds": "0.3, 0.6" }))
            .expect("valid thresholds succeed");
        let Output::Layers(layers) = ok.output else { panic!("expected layers") };
        let OutputLayer::Table(tbl) = &layers[1] else { panic!("expected summary table") };
        assert_eq!(tbl.features.len(), 3);

        let err = classify_susceptibility(&inp, &json!({ "input": "s", "method": "Explicit Thresholds", "thresholds": "0.6, 0.3" }))
            .expect_err("non-increasing thresholds must fail");
        assert!(err.contains("strictly increasing"));
    }
}
