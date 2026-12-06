//! Standalone auditable coarse-landing Collatz certificate verifier.
//!
//! Structure mirrors `CollatzVerifierCore.lean` 1-to-1:
//! 1. **Trusted Leaf Checkers** (`verify_leaf_u64`, `verify_leaf_u128`): simulate candidate
//!    backward step sequences explicitly and verify score `q*e - p*k + phi_end - phi[r % 3^w] >= 0`.
//! 2. **DP & Pruning Tables** (`build_verifier_tables`, `build_ub_odd`).
//! 3. **Exact-`e` DFS & Explorer** (`find_leaf_root`, `find_leaf_exact_*`, `explore_subtree_*`).
//! 4. **Checkpointing & Parallel Orchestrator** (`verify_certificate`).

use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU16, AtomicU64, AtomicU8, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crate::arith::{
    div3_exact_u128, mod3_u128, Fnv64, Pow3Mod, SmallPath, EVEN, MAX_D, MAX_SUBSET_D, ODD,
};
use crate::phi::{check_coarse_table, compute_coarse_potentials, PhiFile};

pub const NEG_INF_I64: i64 = i64::MIN / 4;

#[inline]
fn to_i16(v: i64) -> i16 {
    assert!(
        v >= (i16::MIN as i64) + 1 && v <= (i16::MAX as i64),
        "DP value {v} overflows i16"
    );
    v as i16
}

#[inline]
fn clamp_dp_i16(v: i64) -> i16 {
    assert!(
        v <= (i16::MAX as i64),
        "DP positive value {v} overflows i16::MAX"
    );
    let floor = (i16::MIN as i64) + 256;
    if v < floor {
        floor as i16
    } else {
        v as i16
    }
}

// ============================================================================
// Section 1: Trusted Checkers & Tables
// ============================================================================

pub struct VerifierTables {
    pub w: usize,
    pub mod_w: usize,
    pub tab_d: usize,
    pub ub_j0: usize,
    pub ub_max_j: usize,
    pub phi: Vec<i64>,
    pub max_phi: i64,
    pub max_tail_bonus: i64,
    pub phi_coarse: Vec<Vec<i64>>,
    pub active_roots: Vec<u64>,
    pub inactive_roots: Vec<u64>,
    pub dp_exact: Vec<Vec<i16>>,
    pub ub_odd: Arc<Vec<Vec<i16>>>,
}

/// Independent backward-path verifier (`u64` fast path, `d <= 39`).
#[inline]
pub fn verify_leaf_u64(
    p: i64,
    q: i64,
    r: u64,
    d: usize,
    path: &[u8],
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
) -> bool {
    let k = path.len();
    let s_in = pow3_mod.rem(r, tab.w) as usize;
    if k == 0 || d < tab.w || s_in % 3 == 0 {
        return false;
    }
    let mut cur_r = r;
    let mut cur_d = d;
    let mut e = 0usize;
    for &step in path {
        if step == EVEN {
            if cur_d == 0 {
                return false;
            }
            cur_r += cur_r;
            let cur_pow = pow3[cur_d];
            if cur_r >= cur_pow {
                cur_r -= cur_pow;
            }
        } else if step == ODD {
            if cur_d < 2 || cur_r % 3 != 2 {
                return false;
            }
            cur_d -= 1;
            cur_r = (cur_r * 2 - 1) / 3;
            let cur_pow = pow3[cur_d];
            if cur_r >= cur_pow {
                cur_r -= cur_pow;
            }
            if cur_r % 3 == 0 {
                return false;
            }
            e += 1;
        } else {
            return false;
        }
    }
    if cur_d == 0 {
        return false;
    }
    let phi_end = if cur_d <= tab.w {
        tab.phi_coarse[cur_d][cur_r as usize]
    } else {
        let s_out = pow3_mod.rem(cur_r, tab.w) as usize;
        tab.phi[s_out]
    };
    q * (e as i64) - p * (k as i64) + phi_end - tab.phi[s_in] >= 0
}

/// Independent backward-path verifier (`u128` path for arbitrary `d <= 79`).
pub fn verify_leaf_u128(
    p: i64,
    q: i64,
    r: u128,
    d: usize,
    path: &[u8],
    tab: &VerifierTables,
    pow3: &[u128; MAX_D + 1],
    pow3_mod: &Pow3Mod,
) -> bool {
    let k = path.len();
    let s_in = pow3_mod.rem_u128(r, tab.w) as usize;
    if k == 0 || d < tab.w || s_in % 3 == 0 {
        return false;
    }
    let mut cur_r = r;
    let mut cur_d = d;
    let mut e = 0usize;
    for &step in path {
        if step == EVEN {
            if cur_d == 0 {
                return false;
            }
            cur_r += cur_r;
            let cur_pow = pow3[cur_d];
            if cur_r >= cur_pow {
                cur_r -= cur_pow;
            }
        } else if step == ODD {
            if cur_d < 2 || mod3_u128(cur_r) != 2 {
                return false;
            }
            cur_d -= 1;
            cur_r = div3_exact_u128(cur_r * 2 - 1);
            let cur_pow = pow3[cur_d];
            if cur_r >= cur_pow {
                cur_r -= cur_pow;
            }
            if mod3_u128(cur_r) == 0 {
                return false;
            }
            e += 1;
        } else {
            return false;
        }
    }
    if cur_d == 0 {
        return false;
    }
    let phi_end = if cur_d <= tab.w {
        tab.phi_coarse[cur_d][cur_r as usize]
    } else {
        let s_out = pow3_mod.rem_u128(cur_r, tab.w) as usize;
        tab.phi[s_out]
    };
    q * (e as i64) - p * (k as i64) + phi_end - tab.phi[s_in] >= 0
}

// ============================================================================
// Section 2: DP & Upper-Bound Pruning Tables
// ============================================================================

/// Compute `ub_odd` layers `ub_j0..=ub_max_j` (search pruning guidance; soundness never relies on it).
pub fn build_ub_odd(
    p: i64,
    q: i64,
    ub_j0: usize,
    ub_max_j: usize,
    pow3: &[u64; MAX_SUBSET_D + 1],
) -> Vec<Vec<i16>> {
    let mut ub_odd: Vec<Vec<i16>> = Vec::with_capacity(ub_max_j - ub_j0 + 1);
    let mut prev = vec![0i64; 3];
    for j in 1..=ub_max_j {
        let m = pow3[j + 1] as usize;
        let m_prev = m / 3;
        let mut cur = vec![NEG_INF_I64; m];
        for r in (2..m).step_by(3) {
            let mut nr = (2 * r - 1) / 3;
            if nr >= m_prev {
                nr -= m_prev;
            }
            if nr % 3 != 0 && prev[nr] > NEG_INF_I64 / 2 {
                cur[r] = (q - p) + prev[nr];
            }
        }
        let cyc_len = 2 * m / 3;
        let mut cyc = Vec::with_capacity(cyc_len);
        let mut x = 1usize;
        for _ in 0..cyc_len {
            cyc.push(x);
            x = (2 * x) % m;
        }
        debug_assert_eq!(x, 1);
        for _pass in 0..2 {
            for idx in (0..cyc_len).rev() {
                let c = cyc[idx];
                let nxt = cyc[(idx + 1) % cyc_len];
                if cur[nxt] > NEG_INF_I64 / 2 {
                    let cand = cur[nxt] - p;
                    if cand > cur[c] {
                        cur[c] = cand;
                    }
                }
            }
        }
        if j >= ub_j0 {
            let mut layer = vec![0i16; m];
            for r in 0..m {
                if r % 3 != 0 {
                    assert!(
                        cur[r] > NEG_INF_I64 / 2,
                        "Unreachable ub_odd at j={j}, r={r}"
                    );
                    layer[r] = to_i16(cur[r]);
                }
            }
            ub_odd.push(layer);
        }
        prev = cur;
    }
    ub_odd
}

fn build_dp_exact(
    p: i64,
    q: i64,
    w: usize,
    phi_coarse: &[Vec<i64>],
    tab_d: usize,
    pow3: &[u64; MAX_SUBSET_D + 1],
) -> Vec<Vec<i16>> {
    let mut dp: Vec<Vec<i16>> = vec![Vec::new(); tab_d + 1];
    for cur_d in 1..=tab_d {
        let m = pow3[cur_d] as usize;
        let m_prev = m / 3;
        let mut cur = if cur_d <= w {
            let mut init = vec![NEG_INF_I64; m];
            for r in 0..m {
                if r % 3 != 0 {
                    init[r] = phi_coarse[cur_d][r];
                }
            }
            init
        } else {
            vec![NEG_INF_I64; m]
        };
        if cur_d >= 2 {
            let prev = &dp[cur_d - 1];
            for r in (2..m).step_by(3) {
                let mut nr = (2 * r - 1) / 3;
                if nr >= m_prev {
                    nr -= m_prev;
                }
                if nr % 3 != 0 {
                    let cand = (q - p) + (prev[nr] as i64);
                    if cand > cur[r] {
                        cur[r] = cand;
                    }
                }
            }
        }
        let cyc_len = 2 * m / 3;
        let mut cyc = Vec::with_capacity(cyc_len);
        let mut x = 1usize;
        for _ in 0..cyc_len {
            cyc.push(x);
            x = (2 * x) % m;
        }
        debug_assert_eq!(x, 1);
        for _pass in 0..2 {
            for idx in (0..cyc_len).rev() {
                let c = cyc[idx];
                let nxt = cyc[(idx + 1) % cyc_len];
                if cur[nxt] > NEG_INF_I64 / 2 {
                    let cand = cur[nxt] - p;
                    if cand > cur[c] {
                        cur[c] = cand;
                    }
                }
            }
        }
        let mut layer = vec![0i16; m];
        for r in 0..m {
            if r % 3 != 0 {
                assert!(
                    cur[r] > NEG_INF_I64 / 2,
                    "Unreachable dp_exact at cur_d={cur_d}, r={r}"
                );
                layer[r] = clamp_dp_i16(cur[r]);
            }
        }
        dp[cur_d] = layer;
    }
    dp
}

/// Build validated `VerifierTables` matching `CollatzVerifierCore.verifyCoarseAll`.
pub fn build_verifier_tables(
    p: i64,
    q: i64,
    w: usize,
    phi_in: &[i64],
    tab_d: usize,
    ub_d: usize,
    pow3: &[u64; MAX_SUBSET_D + 1],
) -> VerifierTables {
    build_verifier_tables_with_ub(p, q, w, phi_in, tab_d, ub_d, pow3, None)
}

/// Build validated `VerifierTables` reusing an optional shared `ub_odd` table.
#[allow(clippy::too_many_arguments)]
pub fn build_verifier_tables_with_ub(
    p: i64,
    q: i64,
    w: usize,
    phi_in: &[i64],
    tab_d: usize,
    ub_d: usize,
    pow3: &[u64; MAX_SUBSET_D + 1],
    shared_ub: Option<Arc<Vec<Vec<i16>>>>,
) -> VerifierTables {
    assert!(w >= 1 && w <= 8, "Unsupported w={w}");
    assert!(p > 0 && q > p, "Require 0 < p < q, got {p}/{q}");
    assert!(
        tab_d >= w + 1 && tab_d >= 3 && tab_d <= 16,
        "Invalid tab_d={tab_d} for w={w}"
    );
    assert!(
        ub_d >= tab_d && ub_d <= 16,
        "Invalid ub_d={ub_d} for tab_d={tab_d}"
    );

    let mod_w = pow3[w] as usize;
    assert_eq!(phi_in.len(), mod_w);
    let mut phi = vec![0i64; mod_w];
    let mut max_phi = i64::MIN;
    let mut active_roots = Vec::new();
    let mut inactive_roots = Vec::new();
    for r in 0..mod_w {
        if r % 3 != 0 {
            phi[r] = phi_in[r];
            if phi[r] > max_phi {
                max_phi = phi[r];
            }
            let nxt = (2 * r) % mod_w;
            if phi_in[r] <= phi_in[nxt] - p {
                inactive_roots.push(r as u64);
            } else {
                active_roots.push(r as u64);
            }
        }
    }

    let phi_coarse = compute_coarse_potentials(w, &phi, pow3);
    assert!(
        check_coarse_table(w, &phi, &phi_coarse, pow3),
        "Coarse potential validation failed for w={w}"
    );

    let mut max_tail_bonus = max_phi.max(0);
    for d in 1..w {
        let delta = (w - d) as i64;
        let max_c = phi_coarse[d]
            .iter()
            .enumerate()
            .filter(|&(idx, _)| idx % 3 != 0)
            .map(|(_, &v)| v)
            .fold(0i64, i64::max);
        let cand = delta * (q - p) + max_c;
        if cand > max_tail_bonus {
            max_tail_bonus = cand;
        }
    }

    let r_tab = (tab_d - w).min(tab_d - 2);
    let ub_j0 = r_tab + 1;
    let ub_max_j = ub_d - 1;
    assert!(ub_j0 <= ub_max_j);

    let dp_exact = build_dp_exact(p, q, w, &phi_coarse, tab_d, pow3);
    let ub_odd = match shared_ub {
        Some(u) => u,
        None => Arc::new(build_ub_odd(p, q, ub_j0, ub_max_j, pow3)),
    };

    VerifierTables {
        w,
        mod_w,
        tab_d,
        ub_j0,
        ub_max_j,
        phi,
        max_phi,
        max_tail_bonus,
        phi_coarse,
        active_roots,
        inactive_roots,
        dp_exact,
        ub_odd,
    }
}

// ============================================================================
// Section 3: Exact-e DFS & Subtree Explorer
// ============================================================================

#[inline]
fn greedy_reconstruct_u64(
    mut cr: u64,
    mut cd: usize,
    mut ck: usize,
    mut ce: usize,
    phi_in: i64,
    p: i64,
    q: i64,
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    path_buf: &mut SmallPath,
) {
    loop {
        if cd <= tab.w && q * (ce as i64) - p * (ck as i64) + tab.phi_coarse[cd][cr as usize] - phi_in >= 0 {
            return;
        }
        if cd >= 2 && cr % 3 == 2 {
            let prev_pow = pow3[cd - 1];
            let mut nr = (cr * 2 - 1) / 3;
            if nr >= prev_pow {
                nr -= prev_pow;
            }
            if nr % 3 != 0 {
                let next_best = tab.dp_exact[cd - 1][nr as usize] as i64;
                if q * ((ce + 1) as i64) - p * ((ck + 1) as i64) + next_best - phi_in >= 0 {
                    path_buf.push(ODD);
                    cr = nr;
                    cd -= 1;
                    ck += 1;
                    ce += 1;
                    continue;
                }
            }
        }
        path_buf.push(EVEN);
        let cur_pow = pow3[cd];
        cr += cr;
        if cr >= cur_pow {
            cr -= cur_pow;
        }
        ck += 1;
    }
}

/// Root leaf check at `d = w` (mirrors `CollatzVerifierCore.findLeafRoot`).
#[inline]
pub fn find_leaf_root(
    p: i64,
    q: i64,
    r: u64,
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    path_buf: &mut SmallPath,
) -> bool {
    let w = tab.w;
    let phi_in = tab.phi[r as usize];
    if w >= 2 && r % 3 == 2 {
        let prev_pow = pow3[w - 1];
        let mut nr = (r * 2 - 1) / 3;
        if nr >= prev_pow {
            nr -= prev_pow;
        }
        if nr % 3 != 0 && (q - p) + (tab.dp_exact[w - 1][nr as usize] as i64) - phi_in >= 0 {
            path_buf.clear();
            path_buf.push(ODD);
            greedy_reconstruct_u64(nr, w - 1, 1, 1, phi_in, p, q, tab, pow3, path_buf);
            return true;
        }
    }
    let cur_pow = pow3[w];
    let mut even_r = r + r;
    if even_r >= cur_pow {
        even_r -= cur_pow;
    }
    if -p + (tab.dp_exact[w][even_r as usize] as i64) - phi_in >= 0 {
        path_buf.clear();
        path_buf.push(EVEN);
        greedy_reconstruct_u64(even_r, w, 1, 0, phi_in, p, q, tab, pow3, path_buf);
        return true;
    }
    false
}

fn dfs_exact_u64(
    p: i64,
    q: i64,
    cur_r: u64,
    cur_d: usize,
    k: usize,
    e: usize,
    max_k_cap: usize,
    phi_in: i64,
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    path_buf: &mut SmallPath,
) -> bool {
    if cur_d <= tab.tab_d {
        let best = tab.dp_exact[cur_d][cur_r as usize] as i64;
        if q * (e as i64) - p * (k as i64) + best - phi_in < 0 {
            return false;
        }
        greedy_reconstruct_u64(cur_r, cur_d, k, e, phi_in, p, q, tab, pow3, path_buf);
        return true;
    }

    let rem = cur_d - tab.w;
    let j = rem.min(tab.ub_max_j);
    let idx = pow3_mod.rem(cur_r, j + 1) as usize;
    let ub = (tab.ub_odd[j - tab.ub_j0][idx] as i64)
        + (q - p) * ((rem - j) as i64)
        + tab.max_tail_bonus;
    if q * (e as i64) - p * (k as i64) + ub - phi_in < 0 {
        return false;
    }

    let budget = (q - p) * (rem as i64) + q * (e as i64) + tab.max_tail_bonus - phi_in;
    let cur_pow = pow3[cur_d];
    let prev_pow = pow3[cur_d - 1];
    let mut r_m = cur_r;
    let mut m = 0usize;
    if cur_d == tab.tab_d + 1 {
        let dp_layer = &tab.dp_exact[tab.tab_d];
        while p * ((k + m) as i64) <= budget && k + m + 1 <= max_k_cap {
            if r_m % 3 == 2 {
                let mut nr = (r_m * 2 - 1) / 3;
                if nr >= prev_pow {
                    nr -= prev_pow;
                }
                if nr % 3 != 0 {
                    let next_best = dp_layer[nr as usize] as i64;
                    if q * ((e + 1) as i64) - p * ((k + m + 1) as i64) + next_best - phi_in >= 0 {
                        path_buf.push_evens(m);
                        path_buf.push(ODD);
                        greedy_reconstruct_u64(
                            nr,
                            tab.tab_d,
                            k + m + 1,
                            e + 1,
                            phi_in,
                            p,
                            q,
                            tab,
                            pow3,
                            path_buf,
                        );
                        return true;
                    }
                }
            }
            r_m += r_m;
            if r_m >= cur_pow {
                r_m -= cur_pow;
            }
            m += 1;
        }
        return false;
    }
    while p * ((k + m) as i64) <= budget && k + m + 1 <= max_k_cap {
        if r_m % 3 == 2 {
            let mut nr = (r_m * 2 - 1) / 3;
            if nr >= prev_pow {
                nr -= prev_pow;
            }
            if nr % 3 != 0 {
                let saved = path_buf.len();
                path_buf.push_evens(m);
                path_buf.push(ODD);
                if dfs_exact_u64(
                    p,
                    q,
                    nr,
                    cur_d - 1,
                    k + m + 1,
                    e + 1,
                    max_k_cap,
                    phi_in,
                    tab,
                    pow3,
                    pow3_mod,
                    path_buf,
                ) {
                    return true;
                }
                path_buf.truncate(saved);
            }
        }
        r_m += r_m;
        if r_m >= cur_pow {
            r_m -= cur_pow;
        }
        m += 1;
    }
    false
}

/// Returns `Ok(())` if a leaf path was written to `path_buf`, or `Err(next_min_check_d)` to split.
#[inline]
pub fn find_leaf_exact_u64(
    p: i64,
    q: i64,
    r: u64,
    d: usize,
    max_k_cap: usize,
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    path_buf: &mut SmallPath,
) -> Result<(), usize> {
    let s_in = pow3_mod.rem(r, tab.w) as usize;
    let phi_in = tab.phi[s_in];
    if d <= tab.tab_d {
        if (tab.dp_exact[d][r as usize] as i64) - phi_in < 0 {
            return Err(d + 1);
        }
        path_buf.clear();
        greedy_reconstruct_u64(r, d, 0, 0, phi_in, p, q, tab, pow3, path_buf);
        return Ok(());
    }

    let rem = d - tab.w;
    let j = rem.min(tab.ub_max_j);
    let idx = pow3_mod.rem(r, j + 1) as usize;
    let ub = (tab.ub_odd[j - tab.ub_j0][idx] as i64)
        + (q - p) * ((rem - j) as i64)
        + tab.max_tail_bonus;
    if ub - phi_in < 0 {
        if rem >= tab.ub_max_j {
            let deficit = phi_in - ub;
            let qp = q - p;
            let skip = ((deficit + qp - 1) / qp) as usize;
            return Err(d + skip);
        }
        return Err(d + 1);
    }

    path_buf.clear();
    let budget = (q - p) * (rem as i64) + tab.max_tail_bonus - phi_in;
    let cur_pow = pow3[d];
    let prev_pow = pow3[d - 1];
    let mut r_m = r;
    let mut m = 0usize;
    if d == tab.tab_d + 1 {
        let dp_layer = &tab.dp_exact[tab.tab_d];
        while p * (m as i64) <= budget && m + 1 <= max_k_cap {
            if r_m % 3 == 2 {
                let mut nr = (r_m * 2 - 1) / 3;
                if nr >= prev_pow {
                    nr -= prev_pow;
                }
                if nr % 3 != 0 {
                    let next_best = dp_layer[nr as usize] as i64;
                    if q - p * ((m + 1) as i64) + next_best - phi_in >= 0 {
                        path_buf.clear();
                        path_buf.push_evens(m);
                        path_buf.push(ODD);
                        greedy_reconstruct_u64(
                            nr,
                            tab.tab_d,
                            m + 1,
                            1,
                            phi_in,
                            p,
                            q,
                            tab,
                            pow3,
                            path_buf,
                        );
                        return Ok(());
                    }
                }
            }
            r_m += r_m;
            if r_m >= cur_pow {
                r_m -= cur_pow;
            }
            m += 1;
        }
        return Err(d + 1);
    }
    while p * (m as i64) <= budget && m + 1 <= max_k_cap {
        if r_m % 3 == 2 {
            let mut nr = (r_m * 2 - 1) / 3;
            if nr >= prev_pow {
                nr -= prev_pow;
            }
            if nr % 3 != 0 {
                path_buf.clear();
                path_buf.push_evens(m);
                path_buf.push(ODD);
                if dfs_exact_u64(
                    p,
                    q,
                    nr,
                    d - 1,
                    m + 1,
                    1,
                    max_k_cap,
                    phi_in,
                    tab,
                    pow3,
                    pow3_mod,
                    path_buf,
                ) {
                    return Ok(());
                }
            }
        }
        r_m += r_m;
        if r_m >= cur_pow {
            r_m -= cur_pow;
        }
        m += 1;
    }
    Err(d + 1)
}

// --- Cold u128 fallback for rare branches exceeding MAX_SUBSET_D (d >= 40) ---

#[inline]
fn greedy_reconstruct_u128(
    mut cr: u128,
    mut cd: usize,
    mut ck: usize,
    mut ce: usize,
    phi_in: i64,
    p: i64,
    q: i64,
    tab: &VerifierTables,
    pow3: &[u128; MAX_D + 1],
    path_buf: &mut SmallPath,
) {
    loop {
        if cd <= tab.w && q * (ce as i64) - p * (ck as i64) + tab.phi_coarse[cd][cr as usize] - phi_in >= 0 {
            return;
        }
        if cd >= 2 && mod3_u128(cr) == 2 {
            let prev_pow = pow3[cd - 1];
            let mut nr = div3_exact_u128(cr * 2 - 1);
            if nr >= prev_pow {
                nr -= prev_pow;
            }
            if mod3_u128(nr) != 0 {
                let next_best = tab.dp_exact[cd - 1][nr as usize] as i64;
                if q * ((ce + 1) as i64) - p * ((ck + 1) as i64) + next_best - phi_in >= 0 {
                    path_buf.push(ODD);
                    cr = nr;
                    cd -= 1;
                    ck += 1;
                    ce += 1;
                    continue;
                }
            }
        }
        path_buf.push(EVEN);
        let cur_pow = pow3[cd];
        cr += cr;
        if cr >= cur_pow {
            cr -= cur_pow;
        }
        ck += 1;
    }
}

#[inline]
fn ub_above_tab_u128(
    p: i64,
    q: i64,
    cur_r: u128,
    rem: usize,
    tab: &VerifierTables,
    pow3_mod: &Pow3Mod,
) -> (i64, usize) {
    let j0 = tab.ub_j0;
    let j1 = rem.min(tab.ub_max_j);
    let mut best = NEG_INF_I64;
    for t in j0..j1 {
        let idx = pow3_mod.rem_u128(cur_r, t + 1) as usize;
        let cand = (tab.ub_odd[t - j0][idx] as i64) + tab.max_tail_bonus;
        if cand > best {
            best = cand;
        }
    }
    let r_j1 = pow3_mod.rem_u128(cur_r, j1 + 1) as usize;
    let cand = (tab.ub_odd[j1 - j0][r_j1] as i64)
        + (q - p) * ((rem - j1) as i64)
        + tab.max_tail_bonus;
    if cand > best {
        best = cand;
    }
    (best, j1)
}

#[allow(clippy::too_many_arguments)]
fn dfs_exact_u128(
    p: i64,
    q: i64,
    cur_r: u128,
    cur_d: usize,
    k: usize,
    e: usize,
    max_k_cap: usize,
    phi_in: i64,
    tab: &VerifierTables,
    pow3: &[u128; MAX_D + 1],
    pow3_u64: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    path_buf: &mut SmallPath,
) -> bool {
    if cur_d <= MAX_SUBSET_D {
        return dfs_exact_u64(
            p,
            q,
            cur_r as u64,
            cur_d,
            k,
            e,
            max_k_cap,
            phi_in,
            tab,
            pow3_u64,
            pow3_mod,
            path_buf,
        );
    }

    let rem = cur_d - tab.w;
    let (ub, _) = ub_above_tab_u128(p, q, cur_r, rem, tab, pow3_mod);
    if q * (e as i64) - p * (k as i64) + ub - phi_in < 0 {
        return false;
    }

    let budget = (q - p) * (rem as i64) + q * (e as i64) + tab.max_tail_bonus - phi_in;
    let cur_pow = pow3[cur_d];
    let prev_pow = pow3[cur_d - 1];
    let mut r_m = cur_r;
    let mut m = 0usize;
    while p * ((k + m) as i64) <= budget && k + m + 1 <= max_k_cap {
        if mod3_u128(r_m) == 2 {
            let mut nr = div3_exact_u128(r_m * 2 - 1);
            if nr >= prev_pow {
                nr -= prev_pow;
            }
            if mod3_u128(nr) != 0 {
                let saved = path_buf.len();
                path_buf.push_evens(m);
                path_buf.push(ODD);
                let ok = if cur_d - 1 <= MAX_SUBSET_D {
                    dfs_exact_u64(
                        p,
                        q,
                        nr as u64,
                        cur_d - 1,
                        k + m + 1,
                        e + 1,
                        max_k_cap,
                        phi_in,
                        tab,
                        pow3_u64,
                        pow3_mod,
                        path_buf,
                    )
                } else {
                    dfs_exact_u128(
                        p,
                        q,
                        nr,
                        cur_d - 1,
                        k + m + 1,
                        e + 1,
                        max_k_cap,
                        phi_in,
                        tab,
                        pow3,
                        pow3_u64,
                        pow3_mod,
                        path_buf,
                    )
                };
                if ok {
                    return true;
                }
                path_buf.truncate(saved);
            }
        }
        r_m += r_m;
        if r_m >= cur_pow {
            r_m -= cur_pow;
        }
        m += 1;
    }
    false
}

#[allow(clippy::too_many_arguments)]
pub fn find_leaf_exact_u128(
    p: i64,
    q: i64,
    r: u128,
    d: usize,
    max_k_cap: usize,
    tab: &VerifierTables,
    pow3: &[u128; MAX_D + 1],
    pow3_u64: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    path_buf: &mut SmallPath,
) -> Result<(), usize> {
    let s_in = pow3_mod.rem_u128(r, tab.w) as usize;
    let phi_in = tab.phi[s_in];
    if d <= tab.tab_d {
        if (tab.dp_exact[d][r as usize] as i64) - phi_in < 0 {
            return Err(d + 1);
        }
        path_buf.clear();
        greedy_reconstruct_u128(r, d, 0, 0, phi_in, p, q, tab, pow3, path_buf);
        return Ok(());
    }

    let rem = d - tab.w;
    let (ub, j) = ub_above_tab_u128(p, q, r, rem, tab, pow3_mod);
    if ub - phi_in < 0 {
        if rem >= tab.ub_max_j && j == tab.ub_max_j {
            let deficit = phi_in - ub;
            let qp = q - p;
            let skip = ((deficit + qp - 1) / qp) as usize;
            return Err(d + skip);
        }
        return Err(d + 1);
    }

    path_buf.clear();
    let budget = (q - p) * (rem as i64) + tab.max_tail_bonus - phi_in;
    let cur_pow = pow3[d];
    let prev_pow = pow3[d - 1];
    let mut r_m = r;
    let mut m = 0usize;
    while p * (m as i64) <= budget && m + 1 <= max_k_cap {
        if mod3_u128(r_m) == 2 {
            let mut nr = div3_exact_u128(r_m * 2 - 1);
            if nr >= prev_pow {
                nr -= prev_pow;
            }
            if mod3_u128(nr) != 0 {
                path_buf.clear();
                path_buf.push_evens(m);
                path_buf.push(ODD);
                let ok = if d - 1 <= MAX_SUBSET_D {
                    dfs_exact_u64(
                        p,
                        q,
                        nr as u64,
                        d - 1,
                        m + 1,
                        1,
                        max_k_cap,
                        phi_in,
                        tab,
                        pow3_u64,
                        pow3_mod,
                        path_buf,
                    )
                } else {
                    dfs_exact_u128(
                        p,
                        q,
                        nr,
                        d - 1,
                        m + 1,
                        1,
                        max_k_cap,
                        phi_in,
                        tab,
                        pow3,
                        pow3_u64,
                        pow3_mod,
                        path_buf,
                    )
                };
                if ok {
                    return Ok(());
                }
            }
        }
        r_m += r_m;
        if r_m >= cur_pow {
            r_m -= cur_pow;
        }
        m += 1;
    }
    Err(d + 1)
}

#[derive(Default)]
struct Stats {
    leaves: u64,
    verified: u64,
    max_d: usize,
    max_k: usize,
}

#[allow(clippy::too_many_arguments)]
#[inline]
fn record_verified_leaf(
    d: usize,
    path_len: usize,
    max_leaves: u64,
    t0: Instant,
    progress: bool,
    total_tasks: usize,
    tasks_done: &AtomicUsize,
    last_report_ms: &AtomicU64,
    global_max_d: &AtomicUsize,
    global_leaves: &AtomicU64,
    aborted: &AtomicBool,
    flushed_leaves: &mut u64,
    stats: &mut Stats,
) -> Result<(), &'static str> {
    stats.leaves += 1;
    stats.verified += 1;
    if d > stats.max_d {
        stats.max_d = d;
    }
    if path_len > stats.max_k {
        stats.max_k = path_len;
    }
    if max_leaves > 0 {
        let tot = global_leaves.fetch_add(1, Ordering::Relaxed) + 1;
        *flushed_leaves = stats.leaves;
        if tot >= max_leaves {
            aborted.store(true, Ordering::Relaxed);
            return Err("max_leaves");
        }
    } else if stats.leaves - *flushed_leaves >= 4096 {
        let delta = stats.leaves - *flushed_leaves;
        let tot = global_leaves.fetch_add(delta, Ordering::Relaxed) + delta;
        *flushed_leaves = stats.leaves;
        global_max_d.fetch_max(stats.max_d, Ordering::Relaxed);
        if progress {
            let elapsed_ms = t0.elapsed().as_millis() as u64;
            let prev = last_report_ms.load(Ordering::Relaxed);
            if elapsed_ms.saturating_sub(prev) >= 5000
                && last_report_ms
                    .compare_exchange(prev, elapsed_ms, Ordering::Relaxed, Ordering::Relaxed)
                    .is_ok()
            {
                let secs = (elapsed_ms as f64) / 1000.0;
                let rate = if secs > 0.0 { (tot as f64) / secs } else { 0.0 };
                let done = tasks_done.load(Ordering::Relaxed);
                let md = global_max_d.load(Ordering::Relaxed);
                eprintln!(
                    "[progress t={secs:.1}s tasks={done}/{total_tasks} leaves={tot} max_d={md} rate={rate:.0}/s]"
                );
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn explore_subtree_u128(
    p: i64,
    q: i64,
    r: u128,
    d: usize,
    min_check_d: usize,
    max_d: usize,
    max_k_cap: usize,
    max_leaves: u64,
    deadline: Option<Instant>,
    t0: Instant,
    progress: bool,
    total_tasks: usize,
    tasks_done: &AtomicUsize,
    last_report_ms: &AtomicU64,
    global_max_d: &AtomicUsize,
    tab: &VerifierTables,
    pow3: &[u128; MAX_D + 1],
    pow3_u64: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    global_leaves: &AtomicU64,
    aborted: &AtomicBool,
    flushed_leaves: &mut u64,
    path_buf: &mut SmallPath,
    stats: &mut Stats,
) -> Result<(), &'static str> {
    if aborted.load(Ordering::Relaxed) {
        return Err("aborted");
    }
    if let Some(dl) = deadline {
        if stats.leaves & 255 == 0 && Instant::now() >= dl {
            aborted.store(true, Ordering::Relaxed);
            return Err("timeout");
        }
    }
    let next_min_d = if d >= min_check_d {
        match find_leaf_exact_u128(p, q, r, d, max_k_cap, tab, pow3, pow3_u64, pow3_mod, path_buf)
        {
            Ok(()) => {
                assert!(
                    verify_leaf_u128(p, q, r, d, path_buf.as_slice(), tab, pow3, pow3_mod),
                    "Leaf (u128) verification failed at r={r}, d={d}"
                );
                return record_verified_leaf(
                    d,
                    path_buf.len(),
                    max_leaves,
                    t0,
                    progress,
                    total_tasks,
                    tasks_done,
                    last_report_ms,
                    global_max_d,
                    global_leaves,
                    aborted,
                    flushed_leaves,
                    stats,
                );
            }
            Err(nm) => nm,
        }
    } else {
        min_check_d
    };
    if d >= max_d {
        aborted.store(true, Ordering::Relaxed);
        return Err("max_d");
    }
    let step = pow3[d];
    for child_r in [r, r + step, r + 2 * step] {
        explore_subtree_u128(
            p,
            q,
            child_r,
            d + 1,
            next_min_d,
            max_d,
            max_k_cap,
            max_leaves,
            deadline,
            t0,
            progress,
            total_tasks,
            tasks_done,
            last_report_ms,
            global_max_d,
            tab,
            pow3,
            pow3_u64,
            pow3_mod,
            global_leaves,
            aborted,
            flushed_leaves,
            path_buf,
            stats,
        )?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn explore_subtree_u64(
    p: i64,
    q: i64,
    r: u64,
    d: usize,
    min_check_d: usize,
    max_d: usize,
    max_k_cap: usize,
    max_leaves: u64,
    deadline: Option<Instant>,
    t0: Instant,
    progress: bool,
    total_tasks: usize,
    tasks_done: &AtomicUsize,
    last_report_ms: &AtomicU64,
    global_max_d: &AtomicUsize,
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    pow3_u128: &[u128; MAX_D + 1],
    global_leaves: &AtomicU64,
    aborted: &AtomicBool,
    flushed_leaves: &mut u64,
    path_buf: &mut SmallPath,
    stats: &mut Stats,
) -> Result<(), &'static str> {
    if aborted.load(Ordering::Relaxed) {
        return Err("aborted");
    }
    if let Some(dl) = deadline {
        if stats.leaves & 255 == 0 && Instant::now() >= dl {
            aborted.store(true, Ordering::Relaxed);
            return Err("timeout");
        }
    }
    let next_min_d = if d >= min_check_d {
        match find_leaf_exact_u64(p, q, r, d, max_k_cap, tab, pow3, pow3_mod, path_buf) {
            Ok(()) => {
                assert!(
                    verify_leaf_u64(p, q, r, d, path_buf.as_slice(), tab, pow3, pow3_mod),
                    "Leaf verification failed at r={r}, d={d}"
                );
                return record_verified_leaf(
                    d,
                    path_buf.len(),
                    max_leaves,
                    t0,
                    progress,
                    total_tasks,
                    tasks_done,
                    last_report_ms,
                    global_max_d,
                    global_leaves,
                    aborted,
                    flushed_leaves,
                    stats,
                );
            }
            Err(nm) => nm,
        }
    } else {
        min_check_d
    };
    if d >= max_d {
        aborted.store(true, Ordering::Relaxed);
        return Err("max_d");
    }
    if d >= MAX_SUBSET_D {
        let r128 = r as u128;
        let step128 = pow3_u128[d];
        for child_r in [r128, r128 + step128, r128 + 2 * step128] {
            explore_subtree_u128(
                p,
                q,
                child_r,
                d + 1,
                next_min_d,
                max_d,
                max_k_cap,
                max_leaves,
                deadline,
                t0,
                progress,
                total_tasks,
                tasks_done,
                last_report_ms,
                global_max_d,
                tab,
                pow3_u128,
                pow3,
                pow3_mod,
                global_leaves,
                aborted,
                flushed_leaves,
                path_buf,
                stats,
            )?;
        }
        return Ok(());
    }
    let step = pow3[d];
    for child_r in [r, r + step, r + 2 * step] {
        explore_subtree_u64(
            p,
            q,
            child_r,
            d + 1,
            next_min_d,
            max_d,
            max_k_cap,
            max_leaves,
            deadline,
            t0,
            progress,
            total_tasks,
            tasks_done,
            last_report_ms,
            global_max_d,
            tab,
            pow3,
            pow3_mod,
            pow3_u128,
            global_leaves,
            aborted,
            flushed_leaves,
            path_buf,
            stats,
        )?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn collect_tasks(
    p: i64,
    q: i64,
    r: u64,
    d: usize,
    split_d: usize,
    max_k_cap: usize,
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    path_buf: &mut SmallPath,
    tasks: &mut Vec<(u64, usize)>,
    pre_stats: &mut Stats,
) {
    let hit = if d == tab.w {
        find_leaf_root(p, q, r, tab, pow3, path_buf)
    } else {
        find_leaf_exact_u64(p, q, r, d, max_k_cap, tab, pow3, pow3_mod, path_buf).is_ok()
    };
    if hit {
        assert!(
            verify_leaf_u64(p, q, r, d, path_buf.as_slice(), tab, pow3, pow3_mod),
            "Root/prefix leaf verification failed at r={r}, d={d}"
        );
        pre_stats.leaves += 1;
        pre_stats.verified += 1;
        pre_stats.max_d = pre_stats.max_d.max(d);
        pre_stats.max_k = pre_stats.max_k.max(path_buf.len());
        return;
    }
    if d >= split_d {
        tasks.push((r, d));
        return;
    }
    let step = pow3[d];
    for child_r in [r, r + step, r + 2 * step] {
        collect_tasks(
            p, q, child_r, d + 1, split_d, max_k_cap, tab, pow3, pow3_mod, path_buf, tasks,
            pre_stats,
        );
    }
}

// ============================================================================
// Section 4: Checkpointing & Parallel Certificate Orchestrator
// ============================================================================

#[derive(Clone, Debug)]
pub struct VerifyConfig {
    pub tab_d: usize,
    pub ub_d: usize,
    pub split_d: Option<usize>,
    pub max_d: usize,
    pub max_k_cap: usize,
    pub max_leaves: u64,
    pub timeout_secs: Option<u64>,
    pub threads: usize,
    pub progress: bool,
    pub checkpoint_path: Option<String>,
    pub checkpoint_secs: u64,
}

impl Default for VerifyConfig {
    fn default() -> Self {
        Self {
            tab_d: 13,
            ub_d: 13,
            split_d: None,
            max_d: 60,
            max_k_cap: 200,
            max_leaves: 0,
            timeout_secs: None,
            threads: std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4),
            progress: false,
            checkpoint_path: None,
            checkpoint_secs: 60,
        }
    }
}

#[derive(Clone, Debug)]
pub struct VerifyResult {
    pub active_roots: usize,
    pub inactive_roots: usize,
    pub leaves: u64,
    pub verified: u64,
    pub max_d: usize,
    pub max_k: usize,
    pub elapsed_s: f64,
    pub err: Option<String>,
}

fn write_checkpoint(
    path: &str,
    config_hash: u64,
    task_done: &[AtomicU8],
    task_leaves: &[AtomicU64],
    task_max_d: &[AtomicU16],
    task_max_k: &[AtomicU16],
) -> std::io::Result<()> {
    let tmp_path = format!("{path}.tmp");
    {
        let file = std::fs::File::create(&tmp_path)?;
        let mut w = std::io::BufWriter::new(file);
        writeln!(
            w,
            "# collatz-ckpt hash={config_hash:016x} total_tasks={}",
            task_done.len()
        )?;
        for idx in 0..task_done.len() {
            if task_done[idx].load(Ordering::Acquire) != 0 {
                writeln!(
                    w,
                    "{idx} {} {} {}",
                    task_leaves[idx].load(Ordering::Relaxed),
                    task_max_d[idx].load(Ordering::Relaxed),
                    task_max_k[idx].load(Ordering::Relaxed),
                )?;
            }
        }
        w.flush()?;
    }
    std::fs::rename(&tmp_path, path)
}

#[allow(clippy::too_many_arguments)]
fn load_checkpoint(
    cp: &str,
    config_hash: u64,
    task_done: &mut [AtomicU8],
    task_leaves: &mut [AtomicU64],
    task_max_d: &mut [AtomicU16],
    task_max_k: &mut [AtomicU16],
    resumed_md: &mut usize,
    resumed_mk: &mut usize,
) -> Result<(usize, u64), String> {
    let total_tasks = task_done.len();
    let contents = std::fs::read_to_string(cp)
        .map_err(|e| format!("Failed to read checkpoint {cp}: {e}"))?;
    let mut saw_header = false;
    let mut resumed_done = 0usize;
    let mut resumed_leaves = 0u64;

    for line in contents.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(hdr) = trimmed.strip_prefix('#') {
            let mut file_hash: Option<u64> = None;
            let mut file_tasks: Option<usize> = None;
            for tok in hdr.split_whitespace() {
                if let Some(v) = tok.strip_prefix("hash=") {
                    file_hash = u64::from_str_radix(v, 16).ok();
                } else if let Some(v) = tok.strip_prefix("total_tasks=") {
                    file_tasks = v.parse().ok();
                }
            }
            if file_hash != Some(config_hash) {
                return Err(format!(
                    "Checkpoint config hash mismatch in {cp}: expected {config_hash:016x}, got {file_hash:?}"
                ));
            }
            if file_tasks != Some(total_tasks) {
                return Err(format!(
                    "Checkpoint total_tasks mismatch in {cp}: expected {total_tasks}, got {file_tasks:?}"
                ));
            }
            saw_header = true;
            continue;
        }
        if !saw_header {
            return Err(format!("Checkpoint {cp} missing header before data"));
        }
        let parts: Vec<&str> = trimmed.split_whitespace().collect();
        if parts.len() != 4 {
            return Err(format!("Malformed checkpoint line in {cp}: {trimmed}"));
        }
        let idx: usize = parts[0]
            .parse()
            .map_err(|e| format!("Invalid index in {cp}: {e}"))?;
        let lv: u64 = parts[1]
            .parse()
            .map_err(|e| format!("Invalid leaves in {cp}: {e}"))?;
        let md: u16 = parts[2]
            .parse()
            .map_err(|e| format!("Invalid max_d in {cp}: {e}"))?;
        let mk: u16 = parts[3]
            .parse()
            .map_err(|e| format!("Invalid max_k in {cp}: {e}"))?;
        if idx >= total_tasks {
            return Err(format!("Checkpoint task index {idx} out of range ({total_tasks})"));
        }
        if *task_done[idx].get_mut() == 0 {
            *task_done[idx].get_mut() = 1;
            resumed_done += 1;
            resumed_leaves += lv;
        } else {
            resumed_leaves -= *task_leaves[idx].get_mut();
            resumed_leaves += lv;
        }
        *task_leaves[idx].get_mut() = lv;
        *task_max_d[idx].get_mut() = md;
        *task_max_k[idx].get_mut() = mk;
        *resumed_md = (*resumed_md).max(md as usize);
        *resumed_mk = (*resumed_mk).max(mk as usize);
    }
    if !saw_header {
        return Err(format!("Checkpoint {cp} missing header"));
    }
    Ok((resumed_done, resumed_leaves))
}

/// Exhaustively verify a coarse-landing potential certificate (`PhiFile`).
pub fn verify_certificate(
    cfg: &VerifyConfig,
    cert: &PhiFile,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    pow3_u128: &[u128; MAX_D + 1],
) -> VerifyResult {
    let t0 = Instant::now();
    let max_d = cfg.max_d.min(MAX_D);
    if !(cert.tab_d_ok(cfg.tab_d, cfg.ub_d)) {
        return VerifyResult {
            active_roots: 0,
            inactive_roots: 0,
            leaves: 0,
            verified: 0,
            max_d: 0,
            max_k: 0,
            elapsed_s: t0.elapsed().as_secs_f64(),
            err: Some(format!(
                "Invalid tab_d={}/ub_d={} for w={}",
                cfg.tab_d, cfg.ub_d, cert.w
            )),
        };
    }

    let deadline = cfg.timeout_secs.map(|s| t0 + Duration::from_secs(s));
    let tab = build_verifier_tables(cert.p, cert.q, cert.w, &cert.phi, cfg.tab_d, cfg.ub_d, pow3);
    let active_roots = tab.active_roots.len();
    let inactive_roots = tab.inactive_roots.len();

    let mut pre_stats = Stats::default();
    for &r in &tab.inactive_roots {
        assert!(
            verify_leaf_u64(cert.p, cert.q, r, cert.w, &[EVEN], &tab, pow3, pow3_mod),
            "Coarse inactive [EVEN] verification failed at r={r}"
        );
        pre_stats.leaves += 1;
        pre_stats.verified += 1;
        pre_stats.max_d = pre_stats.max_d.max(cert.w);
        pre_stats.max_k = pre_stats.max_k.max(1);
    }

    let split_d = cfg
        .split_d
        .unwrap_or_else(|| cert.w + if cert.w <= 3 { 8 } else { 7 })
        .max(cert.w)
        .min(max_d)
        .min(MAX_SUBSET_D);

    let mut tasks = Vec::new();
    let mut pre_buf = SmallPath::new();
    for &root in &tab.active_roots {
        collect_tasks(
            cert.p,
            cert.q,
            root,
            cert.w,
            split_d,
            cfg.max_k_cap,
            &tab,
            pow3,
            pow3_mod,
            &mut pre_buf,
            &mut tasks,
            &mut pre_stats,
        );
    }

    if tasks.is_empty() {
        return VerifyResult {
            active_roots,
            inactive_roots,
            leaves: pre_stats.leaves,
            verified: pre_stats.verified,
            max_d: pre_stats.max_d,
            max_k: pre_stats.max_k,
            elapsed_s: t0.elapsed().as_secs_f64(),
            err: None,
        };
    }

    let total_tasks = tasks.len();
    let mut hasher = Fnv64::new();
    hasher.write_u64(cert.w as u64);
    hasher.write_i64(cert.p);
    hasher.write_i64(cert.q);
    hasher.write_u64(split_d as u64);
    hasher.write_u64(cfg.tab_d as u64);
    hasher.write_u64(cfg.ub_d as u64);
    hasher.write_u64(max_d as u64);
    hasher.write_u64(cfg.max_k_cap as u64);
    hasher.write_u64(tab.phi.len() as u64);
    for &v in &tab.phi {
        hasher.write_i64(v);
    }
    hasher.write_u64(total_tasks as u64);
    for &(r, d) in &tasks {
        hasher.write_u64(r);
        hasher.write_u64(d as u64);
    }
    let config_hash = hasher.finish();

    let mut task_done: Vec<AtomicU8> = (0..total_tasks).map(|_| AtomicU8::new(0)).collect();
    let mut task_leaves: Vec<AtomicU64> = (0..total_tasks).map(|_| AtomicU64::new(0)).collect();
    let mut task_max_d: Vec<AtomicU16> = (0..total_tasks).map(|_| AtomicU16::new(0)).collect();
    let mut task_max_k: Vec<AtomicU16> = (0..total_tasks).map(|_| AtomicU16::new(0)).collect();

    let mut resumed_done = 0usize;
    let mut resumed_leaves = 0u64;
    let mut resumed_md = pre_stats.max_d;
    let mut resumed_mk = pre_stats.max_k;
    if let Some(cp) = cfg.checkpoint_path.as_deref() {
        if std::path::Path::new(cp).exists() {
            match load_checkpoint(
                cp,
                config_hash,
                &mut task_done,
                &mut task_leaves,
                &mut task_max_d,
                &mut task_max_k,
                &mut resumed_md,
                &mut resumed_mk,
            ) {
                Ok((rd, rl)) => {
                    resumed_done = rd;
                    resumed_leaves = rl;
                    eprintln!(
                        "[checkpoint loaded {cp} done={resumed_done}/{total_tasks} leaves={resumed_leaves} max_d={resumed_md}]"
                    );
                }
                Err(msg) => {
                    return VerifyResult {
                        active_roots,
                        inactive_roots,
                        leaves: 0,
                        verified: 0,
                        max_d: 0,
                        max_k: 0,
                        elapsed_s: t0.elapsed().as_secs_f64(),
                        err: Some(msg),
                    };
                }
            }
        }
    }

    let next_idx = AtomicUsize::new(0);
    let tasks_done = AtomicUsize::new(resumed_done);
    let last_report_ms = AtomicU64::new(0);
    let last_ckpt_ms = AtomicU64::new(0);
    let ckpt_lock = std::sync::Mutex::new(());
    let global_max_d = AtomicUsize::new(resumed_md);
    let global_leaves = AtomicU64::new(pre_stats.leaves + resumed_leaves);
    let aborted = AtomicBool::new(false);
    let remaining_tasks = total_tasks - resumed_done;
    let num_threads = if remaining_tasks == 0 {
        0
    } else {
        cfg.threads.min(remaining_tasks).max(1)
    };

    let mut worker_stats: Vec<(Stats, Option<&'static str>)> = Vec::with_capacity(num_threads);
    if num_threads > 0 {
        std::thread::scope(|s| {
            let mut handles = Vec::with_capacity(num_threads);
            for _ in 0..num_threads {
                handles.push(s.spawn(|| -> (Stats, Option<&'static str>) {
                    let mut local = Stats::default();
                    let mut flushed = 0u64;
                    let mut path_buf = SmallPath::new();
                    let mut worker_err = None;
                    loop {
                        if aborted.load(Ordering::Relaxed) {
                            worker_err = Some("aborted");
                            break;
                        }
                        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                        if idx >= total_tasks {
                            break;
                        }
                        if task_done[idx].load(Ordering::Relaxed) != 0 {
                            continue;
                        }
                        let (r, d) = tasks[idx];
                        if d >= max_d {
                            aborted.store(true, Ordering::Relaxed);
                            worker_err = Some("max_d");
                            break;
                        }
                        let l0 = local.leaves;
                        let saved_md = local.max_d;
                        let saved_mk = local.max_k;
                        local.max_d = 0;
                        local.max_k = 0;
                        let step = pow3[d];
                        for child_r in [r, r + step, r + 2 * step] {
                            if let Err(e) = explore_subtree_u64(
                                cert.p,
                                cert.q,
                                child_r,
                                d + 1,
                                d + 1,
                                max_d,
                                cfg.max_k_cap,
                                cfg.max_leaves,
                                deadline,
                                t0,
                                cfg.progress,
                                total_tasks,
                                &tasks_done,
                                &last_report_ms,
                                &global_max_d,
                                &tab,
                                pow3,
                                pow3_mod,
                                pow3_u128,
                                &global_leaves,
                                &aborted,
                                &mut flushed,
                                &mut path_buf,
                                &mut local,
                            ) {
                                worker_err = Some(e);
                                break;
                            }
                        }
                        if worker_err.is_some() {
                            local.max_d = saved_md.max(local.max_d);
                            local.max_k = saved_mk.max(local.max_k);
                            break;
                        }
                        let tl = local.leaves - l0;
                        let tmd = local.max_d;
                        let tmk = local.max_k;
                        local.max_d = saved_md.max(tmd);
                        local.max_k = saved_mk.max(tmk);
                        task_leaves[idx].store(tl, Ordering::Relaxed);
                        task_max_d[idx].store(tmd as u16, Ordering::Relaxed);
                        task_max_k[idx].store(tmk as u16, Ordering::Relaxed);
                        task_done[idx].store(1, Ordering::Release);
                        tasks_done.fetch_add(1, Ordering::Relaxed);
                        if cfg.max_leaves == 0 && local.leaves > flushed {
                            let delta = local.leaves - flushed;
                            global_leaves.fetch_add(delta, Ordering::Relaxed);
                            flushed = local.leaves;
                        }
                        if let Some(cp) = cfg.checkpoint_path.as_deref() {
                            if cfg.checkpoint_secs > 0 {
                                let elapsed_ms = t0.elapsed().as_millis() as u64;
                                let prev = last_ckpt_ms.load(Ordering::Relaxed);
                                if elapsed_ms.saturating_sub(prev) >= cfg.checkpoint_secs * 1000
                                    && last_ckpt_ms
                                        .compare_exchange(
                                            prev,
                                            elapsed_ms,
                                            Ordering::Relaxed,
                                            Ordering::Relaxed,
                                        )
                                        .is_ok()
                                {
                                    let _guard = ckpt_lock.lock().unwrap();
                                    write_checkpoint(
                                        cp,
                                        config_hash,
                                        &task_done,
                                        &task_leaves,
                                        &task_max_d,
                                        &task_max_k,
                                    )
                                    .expect("Failed writing periodic checkpoint");
                                }
                            }
                        }
                    }
                    if cfg.max_leaves == 0 && local.leaves > flushed {
                        let delta = local.leaves - flushed;
                        global_leaves.fetch_add(delta, Ordering::Relaxed);
                    }
                    (local, worker_err)
                }));
            }
            for h in handles {
                worker_stats.push(h.join().unwrap());
            }
        });
    }

    if let Some(cp) = cfg.checkpoint_path.as_deref() {
        write_checkpoint(
            cp,
            config_hash,
            &task_done,
            &task_leaves,
            &task_max_d,
            &task_max_k,
        )
        .expect("Failed writing final checkpoint");
    }

    let mut err: Option<&'static str> = None;
    let mut worker_leaves_sum = 0u64;
    for (st, werr) in &worker_stats {
        worker_leaves_sum += st.leaves;
        if let Some(e) = werr {
            let prio = |c: &str| match c {
                "max_d" => 3,
                "timeout" | "max_leaves" => 2,
                _ => 1,
            };
            if err.map_or(true, |cur| prio(e) > prio(cur)) {
                err = Some(e);
            }
        }
    }

    let pre_leaves_count = pre_stats.leaves;
    let mut total = pre_stats;
    if err.is_none() {
        for idx in 0..total_tasks {
            assert_eq!(
                task_done[idx].load(Ordering::Acquire),
                1,
                "Incomplete task {idx}/{total_tasks} despite no error"
            );
            let lv = task_leaves[idx].load(Ordering::Relaxed);
            total.leaves += lv;
            total.verified += lv;
            total.max_d = total.max_d.max(task_max_d[idx].load(Ordering::Relaxed) as usize);
            total.max_k = total.max_k.max(task_max_k[idx].load(Ordering::Relaxed) as usize);
        }
        if resumed_done == 0 {
            assert_eq!(total.leaves, pre_leaves_count + worker_leaves_sum);
        }
    } else {
        total.leaves += resumed_leaves + worker_leaves_sum;
        total.verified += resumed_leaves + worker_leaves_sum;
        total.max_d = resumed_md;
        total.max_k = resumed_mk;
        for (st, _) in &worker_stats {
            total.max_d = total.max_d.max(st.max_d);
            total.max_k = total.max_k.max(st.max_k);
        }
    }

    VerifyResult {
        active_roots,
        inactive_roots,
        leaves: total.leaves,
        verified: total.verified,
        max_d: total.max_d,
        max_k: total.max_k,
        elapsed_s: t0.elapsed().as_secs_f64(),
        err: err.map(|s| s.to_string()),
    }
}

impl PhiFile {
    fn tab_d_ok(&self, tab_d: usize, ub_d: usize) -> bool {
        (1..=8).contains(&self.w)
            && self.p > 0
            && self.q > self.p
            && tab_d >= self.w + 1
            && tab_d >= 3
            && tab_d <= 16
            && ub_d >= tab_d
            && ub_d <= 16
    }
}
