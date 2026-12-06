use std::path::PathBuf;

use collatz_search::arith::{
    build_pow3, build_pow3_u64, div3_exact_u128, mod3_u128, Fnv64, Pow3Mod, SmallPath, EVEN,
    MAX_SUBSET_D, ODD,
};
use collatz_search::phi::{
    check_coarse_table, compute_coarse_potentials, find_anchor, load_phi_file, verify_anchor,
};
use collatz_search::verifier::{
    build_verifier_tables, find_leaf_exact_u128, find_leaf_exact_u64, find_leaf_root,
    verify_certificate, verify_leaf_u128, verify_leaf_u64, VerifierTables, VerifyConfig,
};

fn phi_path(rel: &str) -> String {
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push("phis");
    p.push(rel);
    p.to_string_lossy().into_owned()
}

#[test]
fn test_arith_pow3_mod_and_div3() {
    let pow3_u64 = build_pow3_u64();
    let pow3_u128 = build_pow3();
    let pm = Pow3Mod::new(&pow3_u64);

    for d in 1..=16 {
        let md = pm.modulus(d);
        assert_eq!(md, pow3_u64[d]);
        for &x in &[
            0u64,
            1,
            md - 1,
            md,
            md + 1,
            2 * md - 1,
            2 * md,
            pow3_u64[MAX_SUBSET_D],
            u64::MAX - 1,
            u64::MAX,
        ] {
            assert_eq!(pm.rem(x, d), x % md, "rem failed for d={d}, x={x}");
        }
        let md128 = md as u128;
        for &x128 in &[
            0u128,
            1,
            md128 - 1,
            md128,
            md128 + 1,
            u64::MAX as u128,
            1u128 << 64,
            1u128 << 80,
            pow3_u128[42],
            (1u128 << 100) + 12345,
            u128::MAX - 1,
            u128::MAX,
        ] {
            assert_eq!(
                pm.rem_u128(x128, d) as u128,
                x128 % md128,
                "rem_u128 failed for d={d}, x={x128}"
            );
        }
    }

    for &x128 in &[
        0u128,
        1,
        2,
        3,
        u64::MAX as u128,
        1u128 << 64,
        1u128 << 80,
        (1u128 << 100) + 12345,
        u128::MAX - 1,
        u128::MAX,
    ] {
        assert_eq!(mod3_u128(x128) as u128, x128 % 3);
        let mult3 = x128 - (x128 % 3);
        assert_eq!(div3_exact_u128(mult3), mult3 / 3);
    }

    let mut path = SmallPath::new();
    assert!(path.is_empty());
    path.push(ODD);
    path.push_evens(3);
    assert_eq!(path.as_slice(), &[ODD, EVEN, EVEN, EVEN]);
    path.truncate(2);
    assert_eq!(path.as_slice(), &[ODD, EVEN]);
    path.clear();
    assert!(path.is_empty());

    let mut h = Fnv64::new();
    h.write_bytes(b"collatz");
    assert_ne!(h.finish(), 0);
}

#[test]
fn test_phi_files_and_coarse_table_validation() {
    let pow3 = build_pow3_u64();
    for (file, p, q, w) in [
        ("phi_14_29_w3.txt", 14, 29, 3),
        ("phi_1_2_w6.txt", 1, 2, 6),
        ("phi_15_29_w5_v2.txt", 15, 29, 5),
    ] {
        let cert = load_phi_file(&phi_path(file)).unwrap();
        assert_eq!((cert.p, cert.q, cert.w), (p, q, w));
        let coarse = compute_coarse_potentials(cert.w, &cert.phi, &pow3);
        assert!(check_coarse_table(cert.w, &cert.phi, &coarse, &pow3));

        // Perturbing any coprime coarse entry upward by +1 must violate soundness check.
        let mut bad_w = coarse.clone();
        bad_w[cert.w][1] += 1;
        assert!(!check_coarse_table(cert.w, &cert.phi, &bad_w, &pow3));

        if cert.w >= 2 {
            let mut bad_d = coarse.clone();
            bad_d[1][1] += 1;
            assert!(!check_coarse_table(cert.w, &cert.phi, &bad_d, &pow3));
        }
    }

    // Invalid phi files should return clean Errors.
    let tmp = std::env::temp_dir().join("collatz_bad_phi_test.txt");
    let tmp_s = tmp.to_string_lossy().into_owned();
    std::fs::write(&tmp, "1 0\n2 0\n").unwrap();
    assert!(load_phi_file(&tmp_s).is_err());

    std::fs::write(&tmp, "# collatz-phi w=1 p=1 q=3 coarse=1\n1 0\n3 0\n").unwrap();
    assert!(load_phi_file(&tmp_s).is_err());

    std::fs::write(&tmp, "# collatz-phi w=1 p=1 q=3 coarse=1\n1 0\n1 0\n").unwrap();
    assert!(load_phi_file(&tmp_s).is_err());
    let _ = std::fs::remove_file(&tmp);
}

#[test]
fn test_anchor_verification_positive_and_negative() {
    for (file, exp_margin) in [
        ("phi_14_29_w3.txt", 123),
        ("phi_1_2_w6.txt", 4),
        ("phi_15_29_w5_v2.txt", 43),
    ] {
        let cert = load_phi_file(&phi_path(file)).unwrap();
        let w = find_anchor(cert.p, cert.q, cert.w, &cert.phi).expect("expected valid anchor");
        assert_eq!((w.a0, w.k0, w.e0, w.margin), (31, 67, 39, exp_margin));

        // Invalid starting numbers (<5 or divisible by 3) must be rejected.
        assert!(verify_anchor(cert.p, cert.q, cert.w, &cert.phi, 3).is_none());
        assert!(verify_anchor(cert.p, cert.q, cert.w, &cert.phi, 4).is_none());
        assert!(verify_anchor(cert.p, cert.q, cert.w, &cert.phi, 9).is_none());
    }

    // Raising max_phi beyond the anchor score invalidates a0 = 31.
    let mut cert = load_phi_file(&phi_path("phi_14_29_w3.txt")).unwrap();
    cert.phi[1] = 10_000;
    assert!(verify_anchor(cert.p, cert.q, cert.w, &cert.phi, 31).is_none());
}

#[test]
fn test_u64_u128_equivalence_and_high_depth_boundary() {
    let pow3_u64 = build_pow3_u64();
    let pow3_u128 = build_pow3();
    let pm = Pow3Mod::new(&pow3_u64);

    for (file, tab_d) in [("phi_14_29_w3.txt", 12), ("phi_1_2_w6.txt", 13)] {
        let cert = load_phi_file(&phi_path(file)).unwrap();
        let tab = build_verifier_tables(
            cert.p,
            cert.q,
            cert.w,
            &cert.phi,
            tab_d,
            tab_d,
            &pow3_u64,
        );
        let mut buf64 = SmallPath::new();
        let mut buf128 = SmallPath::new();

        for d in 12..=20usize {
            let mut tested = 0usize;
            for step in 0..400u64 {
                let r = (step * 7919 + 2) % pow3_u64[d];
                if r % 3 == 0 {
                    continue;
                }
                let res64 = find_leaf_exact_u64(
                    cert.p, cert.q, r, d, 100, &tab, &pow3_u64, &pm, &mut buf64,
                );
                let res128 = find_leaf_exact_u128(
                    cert.p,
                    cert.q,
                    r as u128,
                    d,
                    100,
                    &tab,
                    &pow3_u128,
                    &pow3_u64,
                    &pm,
                    &mut buf128,
                );
                assert_eq!(res64, res128, "u64 vs u128 mismatch for {file} d={d} r={r}");
                if res64.is_ok() {
                    assert!(verify_leaf_u64(
                        cert.p,
                        cert.q,
                        r,
                        d,
                        buf64.as_slice(),
                        &tab,
                        &pow3_u64,
                        &pm
                    ));
                    assert!(verify_leaf_u128(
                        cert.p,
                        cert.q,
                        r as u128,
                        d,
                        buf128.as_slice(),
                        &tab,
                        &pow3_u128,
                        &pm
                    ));
                }
                tested += 1;
            }
            assert!(tested > 200);
        }
    }

    // Exercise u128 path directly beyond 3^39 (MAX_SUBSET_D) at d = 40, 41, 42.
    let cert = load_phi_file(&phi_path("phi_1_2_w6.txt")).unwrap();
    let tab = build_verifier_tables(cert.p, cert.q, cert.w, &cert.phi, 13, 13, &pow3_u64);
    let mut buf128 = SmallPath::new();
    let mut deep_hits = 0usize;
    for d in 40..=42usize {
        for idx in 0..120u128 {
            let base = (idx * 1_000_003 + 2) % (pow3_u128[d - 1]);
            let r = base + (idx % 3) * pow3_u128[d - 1];
            if mod3_u128(r) == 0 {
                continue;
            }
            if find_leaf_exact_u128(
                cert.p,
                cert.q,
                r,
                d,
                100,
                &tab,
                &pow3_u128,
                &pow3_u64,
                &pm,
                &mut buf128,
            )
            .is_ok()
            {
                assert!(verify_leaf_u128(
                    cert.p,
                    cert.q,
                    r,
                    d,
                    buf128.as_slice(),
                    &tab,
                    &pow3_u128,
                    &pm
                ));
                deep_hits += 1;
            }
        }
    }
    assert!(deep_hits > 0, "expected verified leaves at d >= 40");
}

fn collect_sample_leaves(
    p: i64,
    q: i64,
    r: u64,
    d: usize,
    max_d: usize,
    limit: usize,
    tab: &VerifierTables,
    pow3: &[u64; MAX_SUBSET_D + 1],
    pm: &Pow3Mod,
    out: &mut Vec<(u64, usize, Vec<u8>)>,
) {
    if out.len() >= limit || d > max_d {
        return;
    }
    let mut buf = SmallPath::new();
    let hit = if d == tab.w {
        find_leaf_root(p, q, r, tab, pow3, &mut buf)
    } else {
        find_leaf_exact_u64(p, q, r, d, 100, tab, pow3, pm, &mut buf).is_ok()
    };
    if hit {
        out.push((r, d, buf.as_slice().to_vec()));
        return;
    }
    if d < max_d {
        let step = pow3[d];
        for child_r in [r, r + step, r + 2 * step] {
            collect_sample_leaves(p, q, child_r, d + 1, max_d, limit, tab, pow3, pm, out);
        }
    }
}

#[test]
fn test_concrete_forward_collatz_simulation_and_negative_leaf_checks() {
    let pow3_u64 = build_pow3_u64();
    let pow3_u128 = build_pow3();
    let pm = Pow3Mod::new(&pow3_u64);

    let cert = load_phi_file(&phi_path("phi_14_29_w3.txt")).unwrap();
    let tab = build_verifier_tables(cert.p, cert.q, cert.w, &cert.phi, 12, 12, &pow3_u64);

    let mut samples = Vec::new();
    // Include inactive root [EVEN] as well as active subtrees down to d = 18.
    for &r in &tab.inactive_roots {
        samples.push((r, tab.w, vec![EVEN]));
    }
    for &r in &tab.active_roots {
        collect_sample_leaves(
            cert.p, cert.q, r, tab.w, 18, 100, &tab, &pow3_u64, &pm, &mut samples,
        );
    }
    assert!(samples.len() >= 60);

    for &(r, d, ref path) in &samples {
        assert!(verify_leaf_u64(
            cert.p, cert.q, r, d, path, &tab, &pow3_u64, &pm
        ));
        assert!(verify_leaf_u128(
            cert.p,
            cert.q,
            r as u128,
            d,
            path,
            &tab,
            &pow3_u128,
            &pm
        ));

        for t in 1u128..=3 {
            let a = (r as u128) + t * pow3_u128[d];
            assert!(a >= 5 && mod3_u128(a) != 0);

            // Follow backward steps in Z cleanly and check divisibility/bounds.
            let mut cur = a;
            for &step in path {
                if step == EVEN {
                    cur = cur.checked_mul(2).unwrap();
                } else {
                    assert_eq!(mod3_u128(cur), 2);
                    cur = (2 * cur - 1) / 3;
                }
                assert!(cur >= 5 && mod3_u128(cur) != 0);
            }
            let a_prime = cur;

            // Simulate actual forward Collatz map T(x) for k = path.len() steps from a_prime.
            let mut x = a_prime;
            let mut e_fwd = 0usize;
            for _ in 0..path.len() {
                if x & 1 == 0 {
                    x >>= 1;
                } else {
                    x = (3 * x + 1) >> 1;
                    e_fwd += 1;
                }
            }
            assert_eq!(x, a, "forward T^k(a') did not recover a");
            let phi_in = tab.phi[(a % (tab.mod_w as u128)) as usize];
            let phi_out = tab.phi[(a_prime % (tab.mod_w as u128)) as usize];
            assert!(
                cert.q * (e_fwd as i64) - cert.p * (path.len() as i64) + phi_out - phi_in >= 0
            );
        }
    }

    // Soundness negative checks on a valid deep leaf path.
    let (r0, d0, valid_path) = samples
        .iter()
        .find(|(_, d, p)| *d > tab.w && p.len() >= 2)
        .cloned()
        .unwrap();
    assert!(!verify_leaf_u64(
        cert.p, cert.q, r0, d0, &[], &tab, &pow3_u64, &pm
    ));
    assert!(!verify_leaf_u64(
        cert.p,
        cert.q,
        3,
        tab.w,
        &[EVEN],
        &tab,
        &pow3_u64,
        &pm
    ));
    assert!(!verify_leaf_u64(
        cert.p,
        cert.q,
        r0,
        d0,
        &valid_path[..valid_path.len() - 1],
        &tab,
        &pow3_u64,
        &pm
    ));
    let mut flipped = valid_path.clone();
    flipped[0] = if flipped[0] == EVEN { ODD } else { EVEN };
    assert!(!verify_leaf_u64(
        cert.p, cert.q, r0, d0, &flipped, &tab, &pow3_u64, &pm
    ));
    assert!(!verify_leaf_u128(
        cert.p,
        cert.q,
        r0 as u128,
        d0,
        &flipped,
        &tab,
        &pow3_u128,
        &pm
    ));
}

#[test]
fn test_regression_14_29_and_checkpoint_and_failure() {
    let pow3_u64 = build_pow3_u64();
    let pow3_mod = Pow3Mod::new(&pow3_u64);
    let pow3_u128 = build_pow3();

    let cert = load_phi_file(&phi_path("phi_14_29_w3.txt")).unwrap();
    let cp = std::env::temp_dir().join("collatz_test_ckpt_14_29.txt");
    let cp_s = cp.to_string_lossy().into_owned();
    let _ = std::fs::remove_file(&cp);

    let cfg = VerifyConfig {
        tab_d: 12,
        ub_d: 12,
        split_d: Some(7),
        max_d: 26,
        max_k_cap: 46,
        checkpoint_path: Some(cp_s.clone()),
        checkpoint_secs: 0,
        ..Default::default()
    };

    let res = verify_certificate(&cfg, &cert, &pow3_u64, &pow3_mod, &pow3_u128);
    assert!(res.err.is_none(), "unexpected error: {:?}", res.err);
    assert_eq!(res.leaves, 127_020);
    assert_eq!(res.verified, 127_020);
    assert_eq!(res.max_d, 24);
    assert_eq!(res.max_k, 44);
    assert!(cp.exists());

    // Resuming from the completed checkpoint must return identical counts cleanly.
    let res2 = verify_certificate(&cfg, &cert, &pow3_u64, &pow3_mod, &pow3_u128);
    assert!(res2.err.is_none());
    assert_eq!(res2.leaves, 127_020);
    assert_eq!(res2.verified, 127_020);

    // Corrupting checkpoint config hash must reject resume.
    let contents = std::fs::read_to_string(&cp).unwrap();
    let mut lines: Vec<String> = contents.lines().map(|l| l.to_string()).collect();
    lines[0] = "# collatz-ckpt hash=deadbeef00000000 total_tasks=999999".to_string();
    std::fs::write(&cp, lines.join("\n")).unwrap();
    let res_bad_ckpt = verify_certificate(&cfg, &cert, &pow3_u64, &pow3_mod, &pow3_u128);
    assert!(res_bad_ckpt.err.is_some());
    let _ = std::fs::remove_file(&cp);

    // Impossible ratio with bounded max_d must fail with max_d error.
    let mut impossible = cert;
    impossible.p = 15;
    impossible.q = 29;
    let cfg_fail = VerifyConfig {
        tab_d: 12,
        ub_d: 12,
        max_d: 14,
        max_k_cap: 46,
        ..Default::default()
    };
    let fail_res = verify_certificate(&cfg_fail, &impossible, &pow3_u64, &pow3_mod, &pow3_u128);
    assert_eq!(fail_res.err.as_deref(), Some("max_d"));
}

#[cfg(not(debug_assertions))]
#[test]
fn test_regression_amano_1_2_release() {
    let pow3_u64 = build_pow3_u64();
    let pow3_mod = Pow3Mod::new(&pow3_u64);
    let pow3_u128 = build_pow3();

    let cert = load_phi_file(&phi_path("phi_1_2_w6.txt")).unwrap();
    let cfg = VerifyConfig {
        tab_d: 13,
        ub_d: 13,
        max_d: 35,
        max_k_cap: 60,
        ..Default::default()
    };
    let res = verify_certificate(&cfg, &cert, &pow3_u64, &pow3_mod, &pow3_u128);
    assert!(res.err.is_none(), "unexpected error: {:?}", res.err);
    assert_eq!(res.leaves, 881_256);
    assert_eq!(res.verified, 881_256);
    assert_eq!(res.max_d, 31);
    assert_eq!(res.max_k, 52);
}
