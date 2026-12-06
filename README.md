# Lower Bounds for the Total Stopping Time of $3x+1$ Iterates

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24880707.svg)](https://doi.org/10.5281/zenodo.24880707)

Lean 4 (`v4.36.0`) formalization and standalone Rust verifier for unconditional asymptotic lower bounds on the compressed $3x+1$ (Collatz) total stopping time $\sigma_\infty(n) \ge c \ln n$ holding for infinitely many positive integers $n$.

All Lean 4 proofs are complete and checked by the Lean kernel. Both $p/q = 14/29$ ($\sigma_\infty(n) \ge 6.1431 \ln n$, Applegate–Lagarias) and $p/q = 1/2$ ($\sigma_\infty(n) \ge 6.9521 \ln n$, Amano) are proved inside Lean via `native_decide`, while $p/q = 15/29$ ($\sigma_\infty(n) \ge 8.0064 \ln n > 8 \ln n$) combines a conditional Lean kernel theorem (`record_15_29_of_verifyCoarseAll`, `record_gt_8_of_verifyCoarseAll`) using only standard foundational axioms with an exhaustive `4,939,639,998`-leaf verification in Rust.

## Summary of Bounds and Certificates

| Ratio $p/q$ | Lower Bound ($\sigma_\infty(n) \ge$) | Prior Certificate | Coarse Certificate | Verification |
| :--- | :--- | :--- | :--- | :--- |
| $1/3$ | $3.0586 \ln n$ ($3.05864$) | — | `12` leaves | Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`) |
| $2/5$ | $3.9416 \ln n$ ($3.94163$) | — | `276` leaves | Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`) |
| $14/29$ | $6.1431 \ln n$ ($6.14316$) | `350,688,758` trees (Applegate–Lagarias, 2003) | `127,020` leaves (`w=3`, `0.0410s` Rust; `0.874s` Lean CLI) | Lean `native_decide` + verified verifier soundness |
| $1/2$ | $6.9521 \ln n$ ($6.95212$) | `19,065,883,794` paths (Amano, 2021) | `881,256` leaves (`w=6`, `0.6698s` Rust; `27.3s` Lean CLI) | Lean `native_decide` + verified verifier soundness |
| $34/67$ | $7.3723 \ln n$ ($7.37232$) | — | `131,108,274` leaves (`w=6`, `284.60s` Rust) | Rust exhaustive verification |
| $26/51$ | $7.5148 \ln n$ ($7.51482$) | — | `209,423,736` leaves (`w=6`, `651.83s` Rust) | Rust exhaustive verification |
| $21/41$ | $7.6661 \ln n$ ($7.66616$) | — | `687,635,872` leaves (`w=6`, `2219.72s` Rust) | Rust exhaustive verification |
| $15/29$ | $8.0064 \ln n$ ($8.00644 > 8 \ln n$) | — | `4,939,639,998` leaves (`w=5`, `max_d=42`, `max_k=72`, anchor `a0=31`, margin `+43`, `5.63h` Rust) | Lean kernel bridge + Rust exhaustive verification + `lake exe verify 15/29` |

## Axiom Audit (`#print axioms`)

Every soundness lemma, logarithm inequality, potential check, anchor evaluation (`a0 = 31`, `k0 = 67`, `onesCount = 39`), and conditional `15/29` bridge theorem uses only Lean's standard axioms:

| Theorem | Module | Axioms Reported by `#print axioms` |
| :--- | :--- | :--- |
| `CollatzStoppingTime.infinitely_many_stopping_time_1_3` | `DemoBound` | `[propext, Classical.choice, Quot.sound]` |
| `CollatzStoppingTime.infinitely_many_stopping_time_2_5` | `DemoBound` | `[propext, Classical.choice, Quot.sound]` |
| `CollatzStoppingTime.infinitely_many_explicit_const_of_potential` | `PotentialCert` | `[propext, Classical.choice, Quot.sound]` |
| `CollatzStoppingTime.verifyCoarseAll_sound` | `DPVerifier` | `[propext, Classical.choice, Quot.sound]` |
| `CollatzStoppingTime.infinitely_many_of_verifyCoarseAll` | `DPVerifier` | `[propext, Classical.choice, Quot.sound]` |
| `CollatzStoppingTime.verifyCoarseAll_smoke_1_4` | `DPVerifier` | `does not depend on any axioms` |
| `CollatzStoppingTime.record_15_29_of_verifyCoarseAll` | `Bounds.Record8` | `[propext, Classical.choice, Quot.sound]` |
| `CollatzStoppingTime.record_gt_8_of_verifyCoarseAll` | `Bounds.Record8` | `[propext, Classical.choice, Quot.sound]` |
| `CollatzStoppingTime.applegate_lagarias_bound` | `Bounds.ApplegateLagarias` | `[propext, Classical.choice, Quot.sound, CollatzStoppingTime.verify_14_29._native.native_decide.ax_1_1]` |
| `CollatzStoppingTime.amano_bound` | `Bounds.Amano` | `[propext, Classical.choice, Quot.sound, CollatzStoppingTime.verify_1_2._native.native_decide.ax_1_1]` |

## Repository Layout

```text
CollatzVerifierCore.lean              Mathlib-free computational verifier (precompileModules = true)
CollatzVerifierCore/Potentials.lean   Potential arrays: phi_14_29 (27), phi_1_2 (729), phi_15_29 (243)
VerifyMain.lean                       Native verifier executable (`lake exe verify`)
CollatzStoppingTime/
  Basic.lean                          Map T, ReachesOneIn, onesCount, anchor a0 = 31 (k0 = 67, e0 = 39)
  Certificate.lean                    Backward-tree certificate soundness
  DemoBound.lean                      In-Lean 1/3 and 2/5 stopping-time lower bounds
  PotentialCert.lean                  Multi-scale coarse potential theorem and table soundness
  DPVerifier.lean                     DP layer, upper-bound pruning, and DFS soundness (`verifyCoarseAll_sound`)
  Bounds/ApplegateLagarias.lean       In-Lean 14/29 (6.1431 ln n) theorem
  Bounds/Amano.lean                   In-Lean 1/2 (6.9521 ln n) theorem
  Bounds/Record8.lean                 Conditional 15/29 (8.0064 ln n & > 8 ln n) theorems
paper/
  main.tex, refs.bib                  Companion paper source
  phi_15_29_table.tex, main.pdf       Auto-generated Appendix A table and compiled PDF
rust/
  Cargo.toml                          Zero-dependency Cargo package (`collatz-search`)
  src/lib.rs                          Library root separating verifier core from potential search
  src/arith.rs                        Modular arithmetic mod 3^d, u128 helpers, FNV-64 checksum
  src/phi.rs                          `# collatz-phi` parser, coarse table check, anchor check
  src/verifier.rs                     DP tables, exact-e u64/u128 DFS, independent leaf checker, checkpointing
  src/bin/verify.rs                   Standalone verifier CLI (`--bin verify`)
  src/search.rs, src/bin/search.rs    Coordinate-descent and simulated-annealing potential search (`--bin search`)
  tests/verifier_tests.rs             Unit, u64/u128 equivalence, forward Collatz simulation, and regression tests
  phis/                               Exported potential tables (`phi_14_29_w3.txt`, `phi_1_2_w6.txt`, `phi_15_29_w5_v2.txt`, ...)
```

## Reproducing the Lean 4 Verification

Build all Lean proofs and the native verifier CLI:

```bash
lake build
lake build verify
```

Run the native executable:

```bash
# Applegate-Lagarias 14/29 (~0.88s parallel, ~0.87s serial)
lake exe verify 14/29
lake exe verify 14/29 --serial

# Amano 1/2 (~27.3s parallel)
lake exe verify 1/2

# Single coprime root residue r < 243 for 15/29
lake exe verify 15/29 --root 8
```

Check for unfinished proofs:

```bash
grep -rn "sorry" CollatzStoppingTime/ CollatzVerifierCore* VerifyMain.lean
```

## Reproducing the Rust Tests and Verification

Run the Rust test suite (`6` tests in debug mode; `7` tests in release mode including full `1/2` verification):

```bash
cd rust
cargo test
cargo test --release
```

Run the standalone verifier (`--bin verify`) on exported potential files in `rust/phis/`:

```bash
cd rust

# Applegate-Lagarias 14/29 (127,020 leaves, ~0.041s)
cargo run --release --bin verify -- --phi-file phis/phi_14_29_w3.txt --tab-d 12 --ub-d 12

# Amano 1/2 (881,256 leaves, ~0.67s)
cargo run --release --bin verify -- --phi-file phis/phi_1_2_w6.txt --tab-d 13 --ub-d 13

# 15/29 (4,939,639,998 leaves, 85,646 tasks; ~5.6 hours checkpointed on Apple M1 Pro)
cargo run --release --bin verify -- --phi-file phis/phi_15_29_w5_v2.txt \
  --tab-d 16 --ub-d 16 --split-d 15 --max-d 55 \
  --progress --checkpoint ckpt_verify_15_29_w5.txt --checkpoint-secs 60
```

## Paper and Citation

- Paper source and compiled PDF: [`paper/main.tex`](paper/main.tex), [`paper/main.pdf`](paper/main.pdf)
- Zenodo archive: https://doi.org/10.5281/zenodo.24880707
- Citation metadata: [`CITATION.cff`](CITATION.cff)
- License: Apache License 2.0 ([`LICENSE`](LICENSE))
