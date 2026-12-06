//! Potential-discovery CLI (`collatz-search --bin search`).

use std::process;

use collatz_search::arith::{build_pow3, build_pow3_u64, stopping_const, Pow3Mod};
use collatz_search::phi::{find_anchor, save_phi_file, PhiFile};
use collatz_search::search::{
    load_and_lift_phi, optimize_phi, optimize_phi_mc, padded_phi, SubsetSpec,
};
use collatz_search::verifier::{verify_certificate, VerifyConfig};

fn next_arg<'a>(args: &'a [String], i: &mut usize, flag: &str) -> &'a str {
    *i += 1;
    if *i >= args.len() {
        eprintln!("Missing value for {flag}");
        process::exit(1);
    }
    &args[*i]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut subset_str = String::from("odd-w5");
    let mut p: i64 = 15;
    let mut q: i64 = 29;
    let mut max_d: usize = 60;
    let mut max_k: usize = 200;
    let mut tab_d: usize = 13;
    let mut ub_d_arg: Option<usize> = None;
    let mut eval_d: usize = 12;
    let mut opt_base: f64 = 4.0;
    let mut opt_phi = false;
    let mut opt_mc = false;
    let mut mc_coord = false;
    let mut mc_samples: usize = 400;
    let mut mc_iters: usize = 30;
    let mut mc_topk: usize = 64;
    let mut mc_passes: usize = 1;
    let mut mc_seed: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut phi_file: Option<String> = None;
    let mut save_phi: Option<String> = None;
    let mut verify_after = false;
    let mut threads: usize = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4);

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--subset" => subset_str = next_arg(&args, &mut i, "--subset").to_string(),
            "--p" => p = next_arg(&args, &mut i, "--p").parse().unwrap(),
            "--q" => q = next_arg(&args, &mut i, "--q").parse().unwrap(),
            "--max-d" => max_d = next_arg(&args, &mut i, "--max-d").parse().unwrap(),
            "--max-k" => max_k = next_arg(&args, &mut i, "--max-k").parse().unwrap(),
            "--tab-d" => tab_d = next_arg(&args, &mut i, "--tab-d").parse().unwrap(),
            "--ub-d" => ub_d_arg = Some(next_arg(&args, &mut i, "--ub-d").parse().unwrap()),
            "--eval-d" => eval_d = next_arg(&args, &mut i, "--eval-d").parse().unwrap(),
            "--opt-base" => opt_base = next_arg(&args, &mut i, "--opt-base").parse().unwrap(),
            "--opt-phi" => opt_phi = true,
            "--opt-mc" => opt_mc = true,
            "--mc-coord" => mc_coord = true,
            "--mc-samples" => mc_samples = next_arg(&args, &mut i, "--mc-samples").parse().unwrap(),
            "--mc-iters" => mc_iters = next_arg(&args, &mut i, "--mc-iters").parse().unwrap(),
            "--mc-topk" => mc_topk = next_arg(&args, &mut i, "--mc-topk").parse().unwrap(),
            "--mc-passes" => mc_passes = next_arg(&args, &mut i, "--mc-passes").parse().unwrap(),
            "--mc-seed" => mc_seed = next_arg(&args, &mut i, "--mc-seed").parse().unwrap(),
            "--phi-file" => phi_file = Some(next_arg(&args, &mut i, "--phi-file").to_string()),
            "--save-phi" => save_phi = Some(next_arg(&args, &mut i, "--save-phi").to_string()),
            "--verify" => verify_after = true,
            "--threads" => threads = next_arg(&args, &mut i, "--threads").parse().unwrap(),
            other => {
                eprintln!("Unknown argument: {other}");
                process::exit(1);
            }
        }
        i += 1;
    }

    let ub_d = ub_d_arg.unwrap_or(tab_d);
    let spec = SubsetSpec::from_preset(&subset_str);
    let pow3_u64 = build_pow3_u64();
    let pow3_mod = Pow3Mod::new(&pow3_u64);
    let pow3_u128 = build_pow3();

    let init_phi = phi_file.as_deref().map(|path| {
        load_and_lift_phi(path, p, &spec).unwrap_or_else(|e| {
            eprintln!("Error loading {path}: {e}");
            process::exit(1);
        })
    });

    let after_eval = if opt_phi {
        Some(optimize_phi(
            p,
            q,
            &spec,
            init_phi.as_deref(),
            eval_d,
            opt_base,
            threads,
            &pow3_u64,
        ))
    } else {
        init_phi
    };

    let raw_phi = if opt_mc {
        optimize_phi_mc(
            p,
            q,
            max_d,
            max_k,
            threads,
            tab_d,
            ub_d,
            mc_coord,
            mc_topk,
            mc_passes,
            mc_seed,
            &spec,
            after_eval.as_deref(),
            mc_samples,
            mc_iters,
            &pow3_u64,
            &pow3_mod,
            &pow3_u128,
        )
    } else {
        after_eval.unwrap_or_else(|| vec![0i64; spec.mod_w])
    };

    let full_phi = padded_phi(p, &spec, &raw_phi);
    if let Some(path) = save_phi.as_deref() {
        save_phi_file(path, spec.w, p, q, true, &full_phi).expect("Failed saving --save-phi");
        eprintln!("[save-phi path={path} w={} p/q={p}/{q}]", spec.w);
    }

    if let Some(a) = find_anchor(p, q, spec.w, &full_phi) {
        eprintln!(
            "[anchor p/q={p}/{q}] a0={} k0={} e0={} score={} >= max_phi={} (margin=+{})",
            a.a0, a.k0, a.e0, a.score, a.max_phi, a.margin
        );
    }

    if verify_after {
        let cert = PhiFile {
            w: spec.w,
            p,
            q,
            coarse: true,
            phi: full_phi,
        };
        let cfg = VerifyConfig {
            tab_d,
            ub_d,
            max_d,
            max_k_cap: max_k,
            threads,
            ..Default::default()
        };
        let res = verify_certificate(&cfg, &cert, &pow3_u64, &pow3_mod, &pow3_u128);
        println!(
            "subset={} w={} p/q={}/{} c={:.5} leaves={} max_d={} max_k={} time={:.4}s status={:?}",
            spec.name, spec.w, p, q, stopping_const(p, q), res.leaves, res.max_d, res.max_k, res.elapsed_s, res.err
        );
    }
}
