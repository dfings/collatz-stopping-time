//! Potential file I/O, coarse-table construction/checking, and Collatz anchor verification.

use crate::arith::MAX_SUBSET_D;

/// Parsed coarse-landing potential certificate table (`mod 3^w`).
#[derive(Clone, Debug)]
pub struct PhiFile {
    pub w: usize,
    pub p: i64,
    pub q: i64,
    pub coarse: bool,
    pub phi: Vec<i64>,
}

/// Verified starting anchor `a0 >= 5` (`a0 % 3 != 0`) reaching `1` with positive score vs `max_phi`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnchorWitness {
    pub a0: u64,
    pub k0: usize,
    pub e0: usize,
    pub score: i64,
    pub max_phi: i64,
    pub margin: i64,
}

/// Parse a `# collatz-phi` file and validate all `2 * 3^(w-1)` coprime entries `r < 3^w` are present.
pub fn load_phi_file(path: &str) -> Result<PhiFile, String> {
    let contents = std::fs::read_to_string(path)
        .map_err(|e| format!("Failed to read phi file {path}: {e}"))?;
    let mut w_opt: Option<usize> = None;
    let mut p_opt: Option<i64> = None;
    let mut q_opt: Option<i64> = None;
    let mut coarse = false;
    let mut entries: Vec<(usize, i64)> = Vec::new();

    for line in contents.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(hdr) = trimmed.strip_prefix('#') {
            for tok in hdr.split_whitespace() {
                if let Some(v) = tok.strip_prefix("w=") {
                    w_opt = v.parse().ok();
                } else if let Some(v) = tok.strip_prefix("p=") {
                    p_opt = v.parse().ok();
                } else if let Some(v) = tok.strip_prefix("q=") {
                    q_opt = v.parse().ok();
                } else if let Some(v) = tok.strip_prefix("coarse=") {
                    coarse = v == "1" || v == "true";
                }
            }
            continue;
        }
        let mut it = trimmed.split_whitespace();
        let r_s = it
            .next()
            .ok_or_else(|| format!("Malformed line in {path}: {trimmed}"))?;
        let v_s = it
            .next()
            .ok_or_else(|| format!("Malformed line in {path}: {trimmed}"))?;
        if it.next().is_some() {
            return Err(format!("Extra tokens in {path}: {trimmed}"));
        }
        let r: usize = r_s
            .parse()
            .map_err(|e| format!("Invalid residue '{r_s}' in {path}: {e}"))?;
        let val: i64 = v_s
            .parse()
            .map_err(|e| format!("Invalid value '{v_s}' in {path}: {e}"))?;
        entries.push((r, val));
    }

    let w = w_opt.ok_or_else(|| format!("Missing w= header in {path}"))?;
    let p = p_opt.ok_or_else(|| format!("Missing p= header in {path}"))?;
    let q = q_opt.ok_or_else(|| format!("Missing q= header in {path}"))?;
    if !(1..=8).contains(&w) {
        return Err(format!("Unsupported w={w} in {path} (expected 1..=8)"));
    }
    if !(0 < p && p < q) {
        return Err(format!("Invalid ratio p/q={p}/{q} in {path}"));
    }

    let mod_w = 3usize.pow(w as u32);
    let mut phi = vec![0i64; mod_w];
    let mut seen = vec![false; mod_w];
    for &(r, val) in &entries {
        if r >= mod_w || r % 3 == 0 {
            return Err(format!("Invalid coprime residue r={r} for 3^{w}={mod_w} in {path}"));
        }
        if seen[r] {
            return Err(format!("Duplicate residue r={r} in {path}"));
        }
        seen[r] = true;
        phi[r] = val;
    }

    let expected = 2 * mod_w / 3;
    let count = seen.iter().filter(|&&b| b).count();
    if count != expected {
        return Err(format!(
            "Incomplete coprime table in {path}: expected {expected} entries for w={w}, found {count}"
        ));
    }

    Ok(PhiFile {
        w,
        p,
        q,
        coarse,
        phi,
    })
}

pub fn save_phi_file(
    path: &str,
    w: usize,
    p: i64,
    q: i64,
    coarse: bool,
    phi: &[i64],
) -> std::io::Result<()> {
    let mod_w = 3usize.pow(w as u32);
    assert_eq!(phi.len(), mod_w);
    let mut out = format!(
        "# collatz-phi w={w} p={p} q={q} coarse={}\n",
        if coarse { 1 } else { 0 }
    );
    for (r, &val) in phi.iter().enumerate() {
        if r % 3 != 0 {
            out.push_str(&format!("{r} {val}\n"));
        }
    }
    std::fs::write(path, out)
}

/// Build multi-scale minima `coarse[1..=w]` from `phi` (`coarse[d][r] = min over 3^(w-d) lifts`).
pub fn compute_coarse_potentials(
    w: usize,
    phi: &[i64],
    pow3: &[u64; MAX_SUBSET_D + 1],
) -> Vec<Vec<i64>> {
    let mut coarse: Vec<Vec<i64>> = vec![Vec::new(); w + 1];
    coarse[w] = phi.to_vec();
    for d in (1..w).rev() {
        let m = pow3[d] as usize;
        let mut arr = vec![0i64; m];
        for r in 0..m {
            if r % 3 != 0 {
                let v0 = coarse[d + 1][r];
                let v1 = coarse[d + 1][r + m];
                let v2 = coarse[d + 1][r + 2 * m];
                arr[r] = v0.min(v1).min(v2);
            }
        }
        coarse[d] = arr;
    }
    coarse
}

/// Soundness check matching Lean's `checkCoarseTable`: verifies `coarse[d][r]` lower-bounds all lifts.
pub fn check_coarse_table(
    w: usize,
    phi: &[i64],
    coarse: &[Vec<i64>],
    pow3: &[u64; MAX_SUBSET_D + 1],
) -> bool {
    if !(1..=MAX_SUBSET_D).contains(&w) {
        return false;
    }
    let mod_w = pow3[w] as usize;
    if phi.len() != mod_w || coarse.len() != w + 1 || coarse[w].len() != mod_w {
        return false;
    }
    for r in 0..mod_w {
        if r % 3 != 0 && coarse[w][r] > phi[r] {
            return false;
        }
    }
    for d in 1..w {
        let m = pow3[d] as usize;
        if coarse[d].len() != m || coarse[d + 1].len() != 3 * m {
            return false;
        }
        for r in 0..m {
            if r % 3 != 0 {
                let v = coarse[d][r];
                if v > coarse[d + 1][r] || v > coarse[d + 1][r + m] || v > coarse[d + 1][r + 2 * m]
                {
                    return false;
                }
            }
        }
    }
    true
}

/// Verify a concrete anchor integer `a0 >= 5` (`a0 % 3 != 0`) for potential `phi` (mod `3^w`).
pub fn verify_anchor(p: i64, q: i64, w: usize, phi: &[i64], a0: u64) -> Option<AnchorWitness> {
    if a0 < 5 || a0 % 3 == 0 {
        return None;
    }
    let mod_w = 3usize.checked_pow(w as u32)?;
    if w == 0 || phi.len() != mod_w {
        return None;
    }
    let max_phi = phi
        .iter()
        .enumerate()
        .filter(|&(r, _)| r % 3 != 0)
        .map(|(_, &v)| v)
        .max()?;

    let mut x = a0 as u128;
    let mut k0 = 0usize;
    let mut e0 = 0usize;
    while x != 1 && k0 < 2000 {
        if x & 1 == 0 {
            x >>= 1;
        } else {
            x = (3 * x + 1) >> 1;
            e0 += 1;
        }
        k0 += 1;
    }
    if x != 1 || e0 == 0 {
        return None;
    }
    let r0 = (a0 % (mod_w as u64)) as usize;
    let score = q * (e0 as i64) - p * (k0 as i64) + phi[r0];
    if score >= max_phi {
        Some(AnchorWitness {
            a0,
            k0,
            e0,
            score,
            max_phi,
            margin: score - max_phi,
        })
    } else {
        None
    }
}

/// Search `a0 in 5..=200_000` for the smallest valid Collatz anchor clearing `max_phi`.
pub fn find_anchor(p: i64, q: i64, w: usize, phi: &[i64]) -> Option<AnchorWitness> {
    for a0 in 5u64..=200_000 {
        if let Some(w_res) = verify_anchor(p, q, w, phi, a0) {
            return Some(w_res);
        }
    }
    None
}
