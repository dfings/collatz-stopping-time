/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzStoppingTime.DPVerifier
import CollatzVerifierCore.Potentials

/-!
# Amano `1/2` (`6.9521 ln n`) Formally Verified Bound

Reproduces Amano (2021) (`~19.07` billion paths / ~1 CPU-year), reducing the search to an
`881,256`-leaf coarse-landing certificate (`w = 6`, `21,635x` smaller) verified inside
Lean 4 (`native_decide`).
-/

namespace CollatzStoppingTime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
-- pure-kernel decide over allBelow (3^6 = 729)
/-- Every coprime residue `r < 3^6` in `phi_1_2` is at most `9`. -/
theorem phi_1_2_maxPhi : ∀ r, r < 3 ^ 6 → r % 3 ≠ 0 → phiVal phi_1_2 r ≤ 9 := by
  have h :
      allBelow (3 ^ 6)
        (fun r => if r % 3 ≠ 0 then decide (phiVal phi_1_2 r ≤ 9) else true) = true := by
    decide
  rw [allBelow_iff] at h
  intro r hr hr3
  have h1 := h r hr
  simpa [hr3] using h1

set_option maxRecDepth 8192 in
/-- Pure-kernel anchor check for `p/q = 1/2` using `a0 = 31` (`k0 = 67`, `e0 = 39`, margin `+4`). -/
theorem phi_1_2_anchor :
    (1 : ℤ) * (67 : ℤ) + (9 : Int) ≤
      (2 : ℤ) * (39 : ℤ) + phiVal phi_1_2 (31 % 3 ^ 6) := by
  decide

set_option linter.style.native false in
/-- Machine-checked DP + pruned-DFS verification of `phi_1_2`. -/
theorem verify_1_2 :
    verifyCoarseAll 1 2 6 phi_1_2 13 13 33 55 = true := by
  native_decide

theorem denom_1_2 : (1 : ℝ) * Real.log 3 < (2 : ℝ) * Real.log 2 := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  linarith

theorem const_1_2 :
    (6.9521 : ℝ) ≤ (2 : ℝ) / ((2 : ℝ) * Real.log 2 - (1 : ℝ) * Real.log 3) := by
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  rw [le_div_iff₀ (sub_pos.mpr denom_1_2)]
  linarith

/-- Amano theorem (`1/2`, explicit constant `6.9521`):
infinitely many positive integers `n` satisfy `σ_∞(n) ≥ 6.9521 ln n`. -/
theorem amano_bound :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1,
      ReachesOneIn n k ∧ (6.9521 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) :=
  infinitely_many_of_verifyCoarseAll
    (hw := by decide)
    (ha05 := by decide)
    (ha03 := by decide)
    reachesOneIn_31
    onesCount_31
    (hk0 := by decide)
    phi_1_2_maxPhi
    phi_1_2_anchor
    verify_1_2
    denom_1_2
    const_1_2

end CollatzStoppingTime
