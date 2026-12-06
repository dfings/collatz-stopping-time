/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzStoppingTime.DPVerifier
import CollatzVerifierCore.Potentials

/-!
# `15/29` (`> 8 ln n`) Pure-Kernel Conditional Bridge Theorem

Zero-`native_decide`, pure-kernel bridge theorem (`[propext, Classical.choice, Quot.sound]` only):
any valid `verifyCoarseAll 15 29 5 phi_15_29 tabD ubD maxD maxKCap = true` run (executed in
standalone `lake exe verify 15/29` or cross-checked against our Rust `4,939,639,998`-leaf
exhaustive proof) yields infinitely many positive integers `n` with `σ_∞(n) ≥ 8.0064 ln n`
and in particular `σ_∞(n) > 8 ln n`.
-/

namespace CollatzStoppingTime

set_option maxRecDepth 8192 in
/-- Every coprime residue `r < 3^5` in `phi_15_29` is at most `112`. -/
theorem phi_15_29_maxPhi : ∀ r, r < 3 ^ 5 → r % 3 ≠ 0 → phiVal phi_15_29 r ≤ 112 := by
  have h :
      allBelow (3 ^ 5)
        (fun r => if r % 3 ≠ 0 then decide (phiVal phi_15_29 r ≤ 112) else true) = true := by
    decide
  rw [allBelow_iff] at h
  intro r hr hr3
  have h1 := h r hr
  simpa [hr3] using h1

set_option maxRecDepth 8192 in
/-- Pure-kernel anchor check for `p/q = 15/29` (`a0 = 31`, `k0 = 67`, `e0 = 39`, margin `+43`). -/
theorem phi_15_29_anchor :
    (15 : ℤ) * (67 : ℤ) + (112 : Int) ≤
      (29 : ℤ) * (39 : ℤ) + phiVal phi_15_29 (31 % 3 ^ 5) := by
  decide

theorem denom_15_29 : (15 : ℝ) * Real.log 3 < (29 : ℝ) * Real.log 2 := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  linarith

theorem const_15_29 :
    (8.0064 : ℝ) ≤ (29 : ℝ) / ((29 : ℝ) * Real.log 2 - (15 : ℝ) * Real.log 3) := by
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  rw [le_div_iff₀ (sub_pos.mpr denom_15_29)]
  linarith

/-- Pure-kernel bridge theorem (`15/29`, `8.0064 ln n`):
conditional only on `verifyCoarseAll 15 29 5 phi_15_29 tabD ubD maxD maxKCap = true`. -/
theorem record_15_29_of_verifyCoarseAll {tabD ubD maxD maxKCap : ℕ}
    (hcert : verifyCoarseAll 15 29 5 phi_15_29 tabD ubD maxD maxKCap = true) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1,
      ReachesOneIn n k ∧ (8.0064 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) :=
  infinitely_many_of_verifyCoarseAll
    (hw := by decide)
    (ha05 := by decide)
    (ha03 := by decide)
    reachesOneIn_31
    onesCount_31
    (hk0 := by decide)
    phi_15_29_maxPhi
    phi_15_29_anchor
    hcert
    denom_15_29
    const_15_29

/-- Strict `> 8 ln n` corollary for arbitrarily large `n`. -/
theorem record_gt_8_of_verifyCoarseAll {tabD ubD maxD maxKCap : ℕ}
    (hcert : verifyCoarseAll 15 29 5 phi_15_29 tabD ubD maxD maxKCap = true) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1,
      ReachesOneIn n k ∧ (8 : ℝ) * Real.log (n : ℝ) < (k : ℝ) := by
  intro N
  obtain ⟨n, hn, k, hk1, hreach, hbound⟩ := record_15_29_of_verifyCoarseAll hcert (max N 2)
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  refine ⟨n, le_trans (le_max_left N 2) hn, k, hk1, hreach, ?_⟩
  nlinarith

end CollatzStoppingTime
