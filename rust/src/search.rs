//! Heuristic potential-discovery optimizer (untrusted certificate generation).

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::Instant;

use crate::arith::{Pow3Mod, SmallPath, MAX_D, MAX_SUBSET_D};
use crate::phi::{compute_coarse_potentials, load_phi_file};
use crate::verifier::{
    build_ub_odd, build_verifier_tables_with_ub, find_leaf_exact_u128, find_leaf_exact_u64,
    find_leaf_root, VerifierTables, NEG_INF_I64,
};

#[derive(Clone, Debug)]
pub struct SubsetSpec {
    pub name: String,
    pub w: usize,
    pub mod_w: usize,
    pub in_s: Vec<bool>,
    pub roots: Vec<u64>,
}

impl SubsetSpec {
    pub fn from_set(name: String, w: usize, members: &[usize]) -> Self {
        assert!((1..=8).contains(&w));
        let mod_w = 3usize.pow(w as u32);
        let mut in_s = vec![false; mod_w];
        let mut roots = Vec::new();
        for &m in members {
            assert!(m < mod_w && m % 3 != 0, "Invalid subset member {m} mod {mod_w}");
            if !in_s[m] {
                in_s[m] = true;
                roots.push(m as u64);
            }
        }
        roots.sort();
        assert!(!roots.is_empty());
        Self {
            name,
            w,
            mod_w,
            in_s,
            roots,
        }
    }

    pub fn from_preset(spec: &str) -> Self {
        match spec {
            "al" => Self::from_set("al".to_string(), 1, &[1, 2]),
            "m9-28" => Self::from_set("m9-28".to_string(), 2, &[2, 8]),
            "m9-8" => Self::from_set("m9-8".to_string(), 2, &[8]),
            "m27-6" => Self::from_set("m27-6".to_string(), 3, &[2, 8, 11, 17, 20, 26]),
            "m27-4" => Self::from_set("m27-4".to_string(), 3, &[2, 17, 20, 26]),
            "m27-2" => Self::from_set("m27-2".to_string(), 3, &[17, 26]),
            "m27-26" => Self::from_set("m27-26".to_string(), 3, &[26]),
            "m81-54" => {
                let members: Vec<usize> = (1..81).filter(|x| x % 3 != 0).collect();
                Self::from_set("m81-54".to_string(), 4, &members)
            }
            "m81-12" => Self::from_set(
                "m81-12".to_string(),
                4,
                &[2, 17, 20, 26, 29, 44, 47, 53, 56, 71, 74, 80],
            ),
            "m81-10" => Self::from_set(
                "m81-10".to_string(),
                4,
                &[2, 20, 26, 44, 47, 53, 56, 71, 74, 80],
            ),
            "m81-8" => Self::from_set("m81-8".to_string(), 4, &[2, 20, 26, 44, 56, 71, 74, 80]),
            "m81-4" => Self::from_set("m81-4".to_string(), 4, &[26, 44, 71, 80]),
            "m81-2" => Self::from_set("m81-2".to_string(), 4, &[26, 80]),
            "m81-80" => Self::from_set("m81-80".to_string(), 4, &[80]),
            "odd-w3" | "odd-w4" | "odd-w5" | "odd-w6" | "odd-w7" | "odd-w8" => {
                let w: usize = spec[5..].parse().unwrap();
                let mod_w = 3usize.pow(w as u32);
                let members: Vec<usize> =
                    (1..mod_w).filter(|x| x % 9 == 2 || x % 9 == 8).collect();
                Self::from_set(spec.to_string(), w, &members)
            }
            other => {
                let parts: Vec<&str> = other.split(':').collect();
                if parts.len() == 3 && parts[0] == "w" {
                    let w: usize = parts[1].parse().expect("Invalid w in subset spec");
                    let members: Vec<usize> = parts[2]
                        .split(',')
                        .map(|x| x.trim().parse().expect("Invalid member in subset spec"))
                        .collect();
                    Self::from_set(other.to_string(), w, &members)
                } else {
                    panic!("Unknown subset preset: {other}");
                }
            }
        }
    }
}

pub fn normalize_phi(spec: &SubsetSpec, phi_in: &[i64]) -> (Vec<i64>, i64) {
    assert_eq!(phi_in.len(), spec.mod_w);
    let mut min_s = i64::MAX;
    for &root in &spec.roots {
        let s = root as usize;
        if phi_in[s] < min_s {
            min_s = phi_in[s];
        }
    }
    let mut phi = vec![0i64; spec.mod_w];
    let mut max_phi = i64::MIN;
    for &root in &spec.roots {
        let s = root as usize;
        let val = phi_in[s] - min_s;
        phi[s] = val;
        if val > max_phi {
            max_phi = val;
        }
    }
    (phi, max_phi)
}

/// Extend a subset potential on `spec.roots` to all coprime residues `mod 3^w` via `EVEN` padding.
pub fn compute_best_pad(p: i64, spec: &SubsetSpec, phi: &[i64]) -> Vec<i64> {
    let mod_w = spec.mod_w;
    let mut val = vec![NEG_INF_I64; mod_w];
    for s in 0..mod_w {
        if spec.in_s[s] {
            val[s] = phi[s];
        }
    }
    let cyc_len = 2 * mod_w / 3;
    let mut cyc = Vec::with_capacity(cyc_len);
    let mut x = 1usize;
    for _ in 0..cyc_len {
        cyc.push(x);
        x = (2 * x) % mod_w;
    }
    debug_assert_eq!(x, 1);
    for _pass in 0..2 {
        for idx in (0..cyc_len).rev() {
            let c = cyc[idx];
            let nxt = cyc[(idx + 1) % cyc_len];
            if val[nxt] > NEG_INF_I64 / 2 {
                let cand = val[nxt] - p;
                if cand > val[c] {
                    val[c] = cand;
                }
            }
        }
    }
    for (r, &v) in val.iter().enumerate() {
        if r % 3 != 0 {
            assert!(v > NEG_INF_I64 / 2, "Unreachable S from {r}");
        }
    }
    val
}

pub fn padded_phi(p: i64, spec: &SubsetSpec, phi_in: &[i64]) -> Vec<i64> {
    let (norm, _) = normalize_phi(spec, phi_in);
    compute_best_pad(p, spec, &norm)
}

pub fn load_and_lift_phi(path: &str, p_new: i64, spec: &SubsetSpec) -> Result<Vec<i64>, String> {
    let loaded = load_phi_file(path)?;
    if loaded.w > spec.w {
        return Err(format!(
            "Cannot lift from larger w_old={} to spec.w={}",
            loaded.w, spec.w
        ));
    }
    let mod_old = 3usize.pow(loaded.w as u32);
    let scale = if loaded.p != p_new && loaded.p > 0 {
        (p_new as f64) / (loaded.p as f64)
    } else {
        1.0
    };
    let mut phi = vec![0i64; spec.mod_w];
    for &root in &spec.roots {
        let r_idx = root as usize;
        let v = loaded.phi[r_idx % mod_old];
        phi[r_idx] = if (scale - 1.0).abs() > 1e-9 {
            ((v as f64) * scale).round() as i64
        } else {
            v
        };
    }
    Ok(phi)
}

fn build_dp_for_eval(
    p: i64,
    q: i64,
    w: usize,
    pad: &[i64],
    phi_coarse: &[Vec<i64>],
    eval_d: usize,
    pow3: &[u64; MAX_SUBSET_D + 1],
) -> Vec<Vec<i64>> {
    let mut dp: Vec<Vec<i64>> = vec![Vec::new(); eval_d + 1];
    for cur_d in 1..=eval_d {
        let m = pow3[cur_d] as usize;
        let m_prev = m / 3;
        let mut cur = vec![0i64; m];
        if cur_d <= w {
            for r in 0..m {
                if r % 3 != 0 {
                    cur[r] = phi_coarse[cur_d][r];
                }
            }
        } else {
            let mod_w = pow3[w] as usize;
            for r in 0..m {
                if r % 3 != 0 {
                    cur[r] = pad[r % mod_w];
                }
            }
        }
        if cur_d > 1 {
            let prev = &dp[cur_d - 1];
            for r in (2..m).step_by(3) {
                let mut nr = (2 * r - 1) / 3;
                if nr >= m_prev {
                    nr -= m_prev;
                }
                if nr % 3 != 0 {
                    let cand = (q - p) + prev[nr];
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
        for _pass in 0..2 {
            for idx in (0..cyc_len).rev() {
                let c = cyc[idx];
                let nxt = cyc[(idx + 1) % cyc_len];
                let cand = cur[nxt] - p;
                if cand > cur[c] {
                    cur[c] = cand;
                }
            }
        }
        dp[cur_d] = cur;
    }
    dp
}

pub fn eval_phi(
    p: i64,
    q: i64,
    spec: &SubsetSpec,
    phi_in: &[i64],
    eval_d: usize,
    opt_base: f64,
    pow3: &[u64; MAX_SUBSET_D + 1],
) -> (f64, u64, Vec<u64>, usize) {
    let pad = padded_phi(p, spec, phi_in);
    let phi_coarse = compute_coarse_potentials(spec.w, &pad, pow3);
    let dp = build_dp_for_eval(p, q, spec.w, &pad, &phi_coarse, eval_d, pow3);
    let pow_eval = pow3[eval_d] as usize;
    let pow_prev = pow3[eval_d - 1] as usize;
    let lifts = pow3[eval_d - spec.w] as usize;
    let dp_cur = &dp[eval_d];
    let dp_prev = &dp[eval_d - 1];
    let mut total_fails = 0u64;
    let mut weighted_score = 0.0f64;
    let mut root_fails = Vec::with_capacity(spec.roots.len());
    let mut active_cnt = 0usize;

    for &root in &spec.roots {
        let s = root as usize;
        let nxt = (2 * s) % spec.mod_w;
        if pad[s] <= pad[nxt] - p {
            root_fails.push(0);
            continue;
        }
        active_cnt += 1;
        let phi_s = pad[s];
        let mut rf = 0u64;
        for m in 0..lifts {
            let r = s + m * spec.mod_w;
            let mut even_r = r + r;
            if even_r >= pow_eval {
                even_r -= pow_eval;
            }
            let mut best_nonempty = -p + dp_cur[even_r];
            if r % 3 == 2 {
                let mut nr = (2 * r - 1) / 3;
                if nr >= pow_prev {
                    nr -= pow_prev;
                }
                if nr % 3 != 0 {
                    let odd_cand = (q - p) + dp_prev[nr];
                    if odd_cand > best_nonempty {
                        best_nonempty = odd_cand;
                    }
                }
            }
            let deficit = phi_s - best_nonempty;
            if deficit > 0 {
                rf += 1;
                total_fails += 1;
                let exp = ((deficit as f64) / (p as f64)).min(25.0);
                weighted_score += opt_base.powf(exp);
            }
        }
        root_fails.push(rf);
    }
    (weighted_score, total_fails, root_fails, active_cnt)
}

#[allow(clippy::too_many_arguments)]
pub fn optimize_phi(
    p: i64,
    q: i64,
    spec: &SubsetSpec,
    init_phi: Option<&[i64]>,
    eval_d_arg: usize,
    opt_base: f64,
    threads: usize,
    pow3: &[u64; MAX_SUBSET_D + 1],
) -> Vec<i64> {
    let t0 = Instant::now();
    let eval_d = eval_d_arg.max(spec.w + 2);
    let cap = (10 * q).max(200);
    let mut phi = match init_phi {
        Some(init) => normalize_phi(spec, init).0,
        None => vec![0i64; spec.mod_w],
    };
    let (init_score, init_fails, mut best_root_fails, init_active) =
        eval_phi(p, q, spec, &phi, eval_d, opt_base, pow3);
    let mut best_score = init_score;
    let mut best_fails = init_fails;
    let mut best_active = init_active;

    if spec.roots.len() > 1 {
        let mut steps = Vec::new();
        let mut s_val = (4 * p).max(4);
        while s_val >= 1 {
            steps.push(s_val);
            if s_val == 1 {
                break;
            }
            s_val /= 2;
        }
        let mut ref_val = p.max(1);
        while ref_val >= 1 {
            steps.push(ref_val);
            if ref_val == 1 {
                break;
            }
            ref_val /= 2;
        }
        for &step in &steps {
            for _pass in 0..10 {
                let base_pad = compute_best_pad(p, spec, &phi);
                let mut candidates: Vec<(usize, i64, Vec<i64>)> =
                    Vec::with_capacity(spec.roots.len() * 2);
                for (ri, &root) in spec.roots.iter().enumerate() {
                    let r_idx = root as usize;
                    let is_active = base_pad[r_idx] > base_pad[(2 * r_idx) % spec.mod_w] - p;
                    for &delta in &[step, -step] {
                        if delta < 0 && !is_active {
                            continue;
                        }
                        let mut cand = phi.clone();
                        cand[r_idx] = base_pad[r_idx] + delta;
                        let (norm_cand, cand_max) = normalize_phi(spec, &cand);
                        if cand_max > cap {
                            continue;
                        }
                        candidates.push((ri, delta, norm_cand));
                    }
                }

                let next_c = AtomicUsize::new(0);
                let num_t = threads.min(candidates.len()).max(1);
                let evals: Vec<Vec<(usize, i64, f64, u64, Vec<u64>, usize)>> =
                    std::thread::scope(|sc| {
                        let mut hs = Vec::with_capacity(num_t);
                        for _ in 0..num_t {
                            hs.push(sc.spawn(|| {
                                let mut out = Vec::new();
                                loop {
                                    let idx = next_c.fetch_add(1, Ordering::Relaxed);
                                    if idx >= candidates.len() {
                                        break;
                                    }
                                    let (_ri, delta, ref nc) = candidates[idx];
                                    let (sc_val, fl, rf, ac) =
                                        eval_phi(p, q, spec, nc, eval_d, opt_base, pow3);
                                    out.push((idx, delta, sc_val, fl, rf, ac));
                                }
                                out
                            }));
                        }
                        hs.into_iter().map(|h| h.join().unwrap()).collect()
                    });

                let mut best_single_idx: Option<usize> = None;
                let mut best_single_sc = best_score;
                let mut best_single_fl = best_fails;
                let mut best_single_rf = Vec::new();
                let mut best_single_ac = best_active;
                let mut root_best_delta: Vec<(f64, i64)> = vec![(0.0, 0); spec.roots.len()];

                for chunk in evals {
                    for (idx, delta, sc_val, fl, rf, ac) in chunk {
                        let ri = candidates[idx].0;
                        let imp = best_score - sc_val;
                        if sc_val < best_single_sc * (1.0 - 1e-9)
                            || ((sc_val - best_single_sc).abs() <= best_single_sc * 1e-9
                                && fl < best_single_fl)
                        {
                            best_single_idx = Some(idx);
                            best_single_sc = sc_val;
                            best_single_fl = fl;
                            best_single_rf = rf;
                            best_single_ac = ac;
                        }
                        if imp > best_score * 1e-9 && imp > root_best_delta[ri].0 {
                            root_best_delta[ri] = (imp, delta);
                        }
                    }
                }

                let mut accepted = false;
                let num_imp = root_best_delta.iter().filter(|&&(imp, _)| imp > 0.0).count();
                if num_imp >= 2 {
                    let mut batch = phi.clone();
                    for (ri, &root) in spec.roots.iter().enumerate() {
                        batch[root as usize] = base_pad[root as usize] + root_best_delta[ri].1;
                    }
                    let (norm_batch, bmax) = normalize_phi(spec, &batch);
                    if bmax <= cap {
                        let (bsc, bfl, brf, bac) =
                            eval_phi(p, q, spec, &norm_batch, eval_d, opt_base, pow3);
                        if bsc < best_single_sc * (1.0 - 1e-9)
                            || ((bsc - best_single_sc).abs() <= best_single_sc * 1e-9
                                && bfl < best_single_fl)
                        {
                            phi = norm_batch;
                            best_score = bsc;
                            best_fails = bfl;
                            best_root_fails = brf;
                            best_active = bac;
                            accepted = true;
                        }
                    }
                }
                if !accepted {
                    if let Some(bidx) = best_single_idx {
                        phi = candidates[bidx].2.clone();
                        best_score = best_single_sc;
                        best_fails = best_single_fl;
                        best_root_fails = best_single_rf;
                        best_active = best_single_ac;
                        accepted = true;
                    }
                }
                if !accepted {
                    break;
                }
            }
        }
    }

    eprintln!(
        "[opt-phi eval_d={eval_d} base={opt_base} p/q={p}/{q} |S|={}] init=(act={init_active}, fails={init_fails}, score={init_score:.1}) -> best=(act={best_active}, fails={best_fails}, score={best_score:.1}) roots={} ({:.3}s)",
        spec.roots.len(),
        best_root_fails.len(),
        t0.elapsed().as_secs_f64()
    );
    phi
}

pub struct Rng64 {
    state: u64,
}

impl Rng64 {
    pub fn new(seed: u64) -> Self {
        let mut s = seed ^ 0x9E37_79B9_7F4A_7C15;
        if s == 0 {
            s = 0xDEAD_BEEF_CAFE_BABE;
        }
        let mut r = Self { state: s };
        r.next_u64();
        r
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    pub fn next_trit(&mut self) -> u64 {
        self.next_u64() % 3
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_mc_root_tasks(
    p: i64,
    q: i64,
    r: u64,
    d: usize,
    strat_d: usize,
    max_k_cap: usize,
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    path_buf: &mut SmallPath,
    open_tasks: &mut Vec<(u64, usize)>,
    pre_leaves: &mut u64,
) {
    let hit = if d == tab.w {
        find_leaf_root(p, q, r, tab, pow3, path_buf)
    } else {
        find_leaf_exact_u64(p, q, r, d, max_k_cap, tab, pow3, pow3_mod, path_buf).is_ok()
    };
    if hit {
        *pre_leaves += 1;
        return;
    }
    if d >= strat_d {
        open_tasks.push((r, d));
        return;
    }
    let step = pow3[d];
    for child_r in [r, r + step, r + 2 * step] {
        collect_mc_root_tasks(
            p, q, child_r, d + 1, strat_d, max_k_cap, tab, pow3, pow3_mod, path_buf, open_tasks,
            pre_leaves,
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub fn estimate_leaves_mc_with_ub(
    p: i64,
    q: i64,
    max_d_arg: usize,
    max_k_cap: usize,
    threads: usize,
    tab_d: usize,
    ub_d: usize,
    spec: &SubsetSpec,
    phi_in: &[i64],
    samples_per_root: usize,
    seed: u64,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    pow3_u128: &[u128; MAX_D + 1],
    shared_ub: Option<Arc<Vec<Vec<i16>>>>,
) -> (f64, Vec<f64>, usize, usize, Vec<u64>) {
    let max_d = max_d_arg.min(MAX_D);
    let full_phi = padded_phi(p, spec, phi_in);
    let tab = build_verifier_tables_with_ub(p, q, spec.w, &full_phi, tab_d, ub_d, pow3, shared_ub);
    let extra_leaves = tab.inactive_roots.len() as f64;
    if tab.active_roots.is_empty() {
        return (extra_leaves, Vec::new(), spec.w, 0, Vec::new());
    }
    let strat_d = (spec.w + if tab.active_roots.len() <= 36 { 7 } else { 6 })
        .max(spec.w)
        .min(tab_d)
        .min(max_d);
    let num_roots = tab.active_roots.len();
    let mut pre_leaves = vec![0u64; num_roots];
    let mut open_tasks: Vec<Vec<(u64, usize)>> = vec![Vec::new(); num_roots];
    let mut path_buf = SmallPath::new();
    for (ri, &root) in tab.active_roots.iter().enumerate() {
        collect_mc_root_tasks(
            p,
            q,
            root,
            spec.w,
            strat_d,
            max_k_cap,
            &tab,
            pow3,
            pow3_mod,
            &mut path_buf,
            &mut open_tasks[ri],
            &mut pre_leaves[ri],
        );
    }

    let next_ri = AtomicUsize::new(0);
    let global_max_d = AtomicUsize::new(strat_d);
    let global_hit_cap = AtomicUsize::new(0);
    let mut root_est = vec![0.0f64; num_roots];
    let num_threads = threads.min(num_roots).max(1);

    let root_results: Vec<(usize, f64)> = std::thread::scope(|s| {
        let mut handles = Vec::with_capacity(num_threads);
        for _ in 0..num_threads {
            handles.push(s.spawn(|| -> Vec<(usize, f64)> {
                let mut local_res = Vec::new();
                let mut buf = SmallPath::new();
                let mut local_md = strat_d;
                let mut local_cap = 0usize;
                loop {
                    let ri = next_ri.fetch_add(1, Ordering::Relaxed);
                    if ri >= num_roots {
                        break;
                    }
                    let open = &open_tasks[ri];
                    if open.is_empty() {
                        local_res.push((ri, pre_leaves[ri] as f64));
                        continue;
                    }
                    let root_val = tab.active_roots[ri];
                    let mut sum_est = 0.0f64;
                    let n_open = open.len();
                    for si in 0..samples_per_root {
                        let sample_seed = seed
                            ^ (root_val.wrapping_mul(0x9E37_79B9_7F4A_7C15))
                            ^ ((si as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
                        let mut rng = Rng64::new(sample_seed);
                        let start_idx = (rng.next_u64() as usize) % n_open;
                        let (mut r, mut d) = open[start_idx];
                        let d0 = d;
                        let mut hit = false;
                        while d < max_d && d < MAX_SUBSET_D {
                            let t = rng.next_trit();
                            r += t * pow3[d];
                            d += 1;
                            if d > local_md {
                                local_md = d;
                            }
                            if find_leaf_exact_u64(
                                p, q, r, d, max_k_cap, &tab, pow3, pow3_mod, &mut buf,
                            )
                            .is_ok()
                            {
                                hit = true;
                                break;
                            }
                        }
                        if !hit && d < max_d {
                            let mut r128 = r as u128;
                            while d < max_d {
                                let t = rng.next_trit() as u128;
                                r128 += t * pow3_u128[d];
                                d += 1;
                                if d > local_md {
                                    local_md = d;
                                }
                                if find_leaf_exact_u128(
                                    p, q, r128, d, max_k_cap, &tab, pow3_u128, pow3, pow3_mod,
                                    &mut buf,
                                )
                                .is_ok()
                                {
                                    hit = true;
                                    break;
                                }
                            }
                        }
                        if !hit {
                            local_cap += 1;
                        }
                        sum_est += 3.0f64.powi((d - d0) as i32);
                    }
                    let est = (pre_leaves[ri] as f64)
                        + (n_open as f64) * (sum_est / (samples_per_root as f64));
                    local_res.push((ri, est));
                }
                global_max_d.fetch_max(local_md, Ordering::Relaxed);
                global_hit_cap.fetch_add(local_cap, Ordering::Relaxed);
                local_res
            }));
        }
        let mut all = Vec::with_capacity(num_roots);
        for h in handles {
            all.extend(h.join().unwrap());
        }
        all
    });

    for (ri, est) in root_results {
        root_est[ri] = est;
    }
    let total: f64 = extra_leaves + root_est.iter().sum::<f64>();
    (
        total,
        root_est,
        global_max_d.load(Ordering::Relaxed),
        global_hit_cap.load(Ordering::Relaxed),
        tab.active_roots,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn optimize_phi_mc(
    p: i64,
    q: i64,
    max_d_arg: usize,
    max_k_cap: usize,
    threads: usize,
    tab_d: usize,
    ub_d: usize,
    mc_coord: bool,
    mc_topk: usize,
    mc_passes: usize,
    mc_seed: u64,
    spec: &SubsetSpec,
    init_phi: Option<&[i64]>,
    samples_per_root: usize,
    iters: usize,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pow3_mod: &Pow3Mod,
    pow3_u128: &[u128; MAX_D + 1],
) -> Vec<i64> {
    let t0 = Instant::now();
    let max_d = max_d_arg.min(MAX_D);
    let cap = (10 * q).max(200);

    let r_tab = (tab_d - spec.w).min(tab_d - 2);
    let ub_j0 = r_tab + 1;
    let ub_max_j = ub_d - 1;
    assert!(ub_j0 <= ub_max_j);
    let shared_ub = Arc::new(build_ub_odd(p, q, ub_j0, ub_max_j, pow3));

    let start_phi = match init_phi {
        Some(init) => normalize_phi(spec, init).0,
        None => {
            let init_eval_d = if spec.roots.len() > 24 { 11 } else { 12 };
            optimize_phi(p, q, spec, None, init_eval_d, 4.0, threads, pow3)
        }
    };

    let val_seed = mc_seed ^ 0xA5A5_5A5A_F0F0_0F0F;
    let val_samples = samples_per_root.max(4000);
    let (init_tot, _, _, _, _) = estimate_leaves_mc_with_ub(
        p,
        q,
        max_d,
        max_k_cap,
        threads,
        tab_d,
        ub_d,
        spec,
        &start_phi,
        samples_per_root,
        mc_seed,
        pow3,
        pow3_mod,
        pow3_u128,
        Some(Arc::clone(&shared_ub)),
    );
    let (
        mut best_val_tot,
        mut best_val_roots,
        mut best_val_md,
        mut best_val_cap,
        mut best_val_active,
    ) = estimate_leaves_mc_with_ub(
        p,
        q,
        max_d,
        max_k_cap,
        threads,
        tab_d,
        ub_d,
        spec,
        &start_phi,
        val_samples,
        val_seed,
        pow3,
        pow3_mod,
        pow3_u128,
        Some(Arc::clone(&shared_ub)),
    );
    let init_val_tot = best_val_tot;
    let mut best_val_phi = start_phi.clone();
    let mut phi = start_phi;
    let mut last_train_tot = init_tot;

    let passes = mc_passes.max(1);
    for pass_idx in 0..passes {
        let round_seed =
            mc_seed.wrapping_add((pass_idx as u64).wrapping_mul(0xD1B5_4A32_D192_ED03));
        let (round_init_tot, mut cur_roots, _, _, mut cur_active) = estimate_leaves_mc_with_ub(
            p,
            q,
            max_d,
            max_k_cap,
            threads,
            tab_d,
            ub_d,
            spec,
            &phi,
            samples_per_root,
            round_seed,
            pow3,
            pow3_mod,
            pow3_u128,
            Some(Arc::clone(&shared_ub)),
        );
        let mut best_tot = round_init_tot;
        let mut best_roots = cur_roots.clone();
        let mut best_active = cur_active.clone();

        if spec.roots.len() > 1 {
            let round_iters = if pass_idx == 0 {
                iters
            } else {
                (iters / 3).max(10)
            };
            let mut eta = (0.35 * (p as f64)).max(0.5);
            let min_eta = (0.02 * (p as f64)).max(0.25);

            for iter in 0..round_iters {
                let active_logs: Vec<f64> = cur_roots
                    .iter()
                    .filter(|&&v| v > 10.0)
                    .map(|&v| (v + 1.0).ln())
                    .collect();
                if active_logs.is_empty() {
                    break;
                }
                let mean_log = active_logs.iter().sum::<f64>() / (active_logs.len() as f64);
                let base_pad = compute_best_pad(p, spec, &phi);

                let mut cand1 = phi.clone();
                for &r in &spec.roots {
                    cand1[r as usize] = base_pad[r as usize];
                }
                for (ri, &root) in cur_active.iter().enumerate() {
                    let log_l = (cur_roots[ri] + 1.0).ln();
                    let delta = (-eta * (log_l - mean_log)).round() as i64;
                    cand1[root as usize] += delta;
                }
                let (norm1, max1) = normalize_phi(spec, &cand1);

                let mut worst_ri = 0usize;
                for (ri, &v) in cur_roots.iter().enumerate() {
                    if v > cur_roots[worst_ri] {
                        worst_ri = ri;
                    }
                }
                let mut cand2 = phi.clone();
                for &r in &spec.roots {
                    cand2[r as usize] = base_pad[r as usize];
                }
                let single_step = eta.max(1.0).round() as i64;
                cand2[cur_active[worst_ri] as usize] -= single_step;
                let (norm2, max2) = normalize_phi(spec, &cand2);

                let mut improved = false;
                for (norm_cand, cand_max) in [(norm1, max1), (norm2, max2)] {
                    if cand_max > cap || norm_cand == phi {
                        continue;
                    }
                    let (tot, roots_e, _, _, act_e) = estimate_leaves_mc_with_ub(
                        p,
                        q,
                        max_d,
                        max_k_cap,
                        threads,
                        tab_d,
                        ub_d,
                        spec,
                        &norm_cand,
                        samples_per_root,
                        round_seed,
                        pow3,
                        pow3_mod,
                        pow3_u128,
                        Some(Arc::clone(&shared_ub)),
                    );
                    if tot < best_tot * (1.0 - 1e-6) {
                        phi = norm_cand;
                        best_tot = tot;
                        cur_roots = roots_e.clone();
                        best_roots = roots_e;
                        cur_active = act_e.clone();
                        best_active = act_e;
                        improved = true;
                    }
                }

                if !improved {
                    eta *= 0.6;
                    if eta < min_eta {
                        break;
                    }
                } else {
                    let target_eta = ((0.35
                        - 0.30 * ((iter as f64) / (round_iters.max(1) as f64)))
                        * (p as f64))
                        .max(min_eta);
                    if eta > target_eta {
                        eta = target_eta;
                    }
                }
            }

            if mc_coord && !best_active.is_empty() {
                let mut step_list = Vec::new();
                let mut st = (p / 2).max(1);
                while st >= 1 {
                    step_list.push(st);
                    if st == 1 {
                        break;
                    }
                    st /= 2;
                }
                for step in step_list {
                    let mut order: Vec<(f64, u64)> = best_roots
                        .iter()
                        .copied()
                        .zip(best_active.iter().copied())
                        .collect();
                    order.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
                    let top_k = if mc_topk == 0 {
                        order.len()
                    } else {
                        mc_topk.min(order.len())
                    };
                    let mut any_imp = false;
                    for &(_, root) in order.iter().take(top_k) {
                        let base_pad = compute_best_pad(p, spec, &phi);
                        for &delta in &[-step, step] {
                            let mut cand = phi.clone();
                            for &r in &spec.roots {
                                cand[r as usize] = base_pad[r as usize];
                            }
                            cand[root as usize] += delta;
                            let (norm_cand, cand_max) = normalize_phi(spec, &cand);
                            if cand_max > cap || norm_cand == phi {
                                continue;
                            }
                            let (tot, roots_e, _, _, act_e) = estimate_leaves_mc_with_ub(
                                p,
                                q,
                                max_d,
                                max_k_cap,
                                threads,
                                tab_d,
                                ub_d,
                                spec,
                                &norm_cand,
                                samples_per_root,
                                round_seed,
                                pow3,
                                pow3_mod,
                                pow3_u128,
                                Some(Arc::clone(&shared_ub)),
                            );
                            if tot < best_tot * (1.0 - 5e-5) {
                                phi = norm_cand;
                                best_tot = tot;
                                best_roots = roots_e;
                                best_active = act_e;
                                any_imp = true;
                                break;
                            }
                        }
                    }
                    if !any_imp && step == 1 {
                        break;
                    }
                }
            }
        }

        last_train_tot = best_tot;
        let (vtot, vroots, vmd, vcap, vact) = estimate_leaves_mc_with_ub(
            p,
            q,
            max_d,
            max_k_cap,
            threads,
            tab_d,
            ub_d,
            spec,
            &phi,
            val_samples,
            val_seed,
            pow3,
            pow3_mod,
            pow3_u128,
            Some(Arc::clone(&shared_ub)),
        );
        if vtot < best_val_tot * (1.0 - 1e-6) {
            best_val_tot = vtot;
            best_val_roots = vroots;
            best_val_md = vmd;
            best_val_cap = vcap;
            best_val_active = vact;
            best_val_phi = phi.clone();
        } else if passes > 1 {
            phi = best_val_phi.clone();
        }
    }

    let mut ranked: Vec<(u64, f64)> = best_val_active
        .iter()
        .zip(best_val_roots.iter())
        .map(|(&r, &v)| (r, v))
        .collect();
    ranked.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
    let top5: Vec<String> = ranked
        .iter()
        .take(5)
        .map(|(r, v)| format!("{r}:{v:.0}"))
        .collect();
    eprintln!(
        "[opt-mc coord={mc_coord} passes={passes} act={}/{} samples={samples_per_root} p/q={p}/{q}] init_est={init_tot:.0} init_val={init_val_tot:.0} -> train_est={last_train_tot:.0} val_est={best_val_tot:.0} val_md={best_val_md} cap_hits={best_val_cap} top5=[{}] ({:.3}s)",
        best_val_active.len(),
        spec.roots.len(),
        top5.join(","),
        t0.elapsed().as_secs_f64()
    );
    best_val_phi
}
