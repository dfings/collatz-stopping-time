//! Standalone auditable certificate verifier CLI (`collatz-search --bin verify`).

use std::process;

use collatz_search::arith::{build_pow3, build_pow3_u64, stopping_const, Pow3Mod};
use collatz_search::phi::{find_anchor, load_phi_file};
use collatz_search::verifier::{verify_certificate, VerifyConfig};

fn print_usage() {
    eprintln!(
        "Usage: verify --phi-file <path> [options]
Options:
  --phi-file <path>       Path to # collatz-phi table (required)
  --p <int>               Override p from header
  --q <int>               Override q from header
  --tab-d <int>           DP table depth (default: 13)
  --ub-d <int>            Upper-bound table depth (default: tab-d)
  --split-d <int>         Work-splitting depth (default: w + 8 or w + 7)
  --max-d <int>           Maximum tree depth (default: 60)
  --max-k <int>           Maximum path length per DFS step (default: 200)
  --max-leaves <int>      Stop after N leaves if > 0 (default: 0)
  --threads <int>         Worker thread count (default: CPU cores)
  --checkpoint <path>     Checkpoint path for resume/save
  --checkpoint-secs <n>   Checkpoint save interval in seconds (default: 60)
  --progress              Print periodic progress updates
  --no-anchor             Skip anchor existence check"
    );
}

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
    let mut phi_file: Option<String> = None;
    let mut p_override: Option<i64> = None;
    let mut q_override: Option<i64> = None;
    let mut tab_d: usize = 13;
    let mut ub_d_arg: Option<usize> = None;
    let mut cfg = VerifyConfig::default();
    let mut check_anchor = true;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--help" | "-h" => {
                print_usage();
                return;
            }
            "--phi-file" => phi_file = Some(next_arg(&args, &mut i, "--phi-file").to_string()),
            "--p" => p_override = Some(next_arg(&args, &mut i, "--p").parse().unwrap()),
            "--q" => q_override = Some(next_arg(&args, &mut i, "--q").parse().unwrap()),
            "--tab-d" => tab_d = next_arg(&args, &mut i, "--tab-d").parse().unwrap(),
            "--ub-d" => ub_d_arg = Some(next_arg(&args, &mut i, "--ub-d").parse().unwrap()),
            "--split-d" => {
                cfg.split_d = Some(next_arg(&args, &mut i, "--split-d").parse().unwrap());
            }
            "--max-d" => cfg.max_d = next_arg(&args, &mut i, "--max-d").parse().unwrap(),
            "--max-k" => cfg.max_k_cap = next_arg(&args, &mut i, "--max-k").parse().unwrap(),
            "--max-leaves" => {
                cfg.max_leaves = next_arg(&args, &mut i, "--max-leaves").parse().unwrap();
            }
            "--threads" => cfg.threads = next_arg(&args, &mut i, "--threads").parse().unwrap(),
            "--checkpoint" => {
                cfg.checkpoint_path = Some(next_arg(&args, &mut i, "--checkpoint").to_string());
            }
            "--checkpoint-secs" => {
                cfg.checkpoint_secs = next_arg(&args, &mut i, "--checkpoint-secs").parse().unwrap();
            }
            "--progress" => cfg.progress = true,
            "--no-anchor" => check_anchor = false,
            other => {
                eprintln!("Unknown argument: {other}");
                print_usage();
                process::exit(1);
            }
        }
        i += 1;
    }

    let Some(path) = phi_file else {
        eprintln!("Error: --phi-file is required");
        print_usage();
        process::exit(1);
    };

    let mut cert = match load_phi_file(&path) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("Error: {e}");
            process::exit(1);
        }
    };
    if let Some(p) = p_override {
        cert.p = p;
    }
    if let Some(q) = q_override {
        cert.q = q;
    }

    cfg.tab_d = tab_d;
    cfg.ub_d = ub_d_arg.unwrap_or(tab_d);

    let pow3_u64 = build_pow3_u64();
    let pow3_mod = Pow3Mod::new(&pow3_u64);
    let pow3_u128 = build_pow3();

    let mut anchor_ok = true;
    if check_anchor {
        match find_anchor(cert.p, cert.q, cert.w, &cert.phi) {
            Some(a) => {
                let mod_w = 3u64.pow(cert.w as u32);
                eprintln!(
                    "[anchor p/q={}/{}] a0={} (mod 3^{}={}) k0={} e0={} score={} >= max_phi={} (margin=+{})",
                    cert.p,
                    cert.q,
                    a.a0,
                    cert.w,
                    a.a0 % mod_w,
                    a.k0,
                    a.e0,
                    a.score,
                    a.max_phi,
                    a.margin
                );
            }
            None => {
                let max_phi = cert
                    .phi
                    .iter()
                    .enumerate()
                    .filter(|&(r, _)| r % 3 != 0)
                    .map(|(_, &v)| v)
                    .max()
                    .unwrap_or(0);
                eprintln!(
                    "[anchor p/q={}/{}] NONE found in [5..200000] clearing max_phi={max_phi}",
                    cert.p, cert.q
                );
                anchor_ok = false;
            }
        }
    }

    let res = verify_certificate(&cfg, &cert, &pow3_u64, &pow3_mod, &pow3_u128);
    let ok = anchor_ok && res.err.is_none() && res.verified == res.leaves;
    let status = match &res.err {
        None if anchor_ok => format!("OK(verified={}/{})", res.verified, res.leaves),
        None => format!("ERR(no_anchor, verified={}/{})", res.verified, res.leaves),
        Some(e) => format!("ERR({e}, verified={}/{})", res.verified, res.leaves),
    };
    println!(
        "p/q={}/{} w={} c={:.5} active={} inactive={} leaves={} max_d={} max_k={} time={:.4}s status={}",
        cert.p,
        cert.q,
        cert.w,
        stopping_const(cert.p, cert.q),
        res.active_roots,
        res.inactive_roots,
        res.leaves,
        res.max_d,
        res.max_k,
        res.elapsed_s,
        status
    );
    if !ok {
        process::exit(1);
    }
}
