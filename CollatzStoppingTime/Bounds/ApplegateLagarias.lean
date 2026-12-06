/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzStoppingTime.DPVerifier
import CollatzVerifierCore.Potentials

/-!
# Applegate–Lagarias `14/29` (`6.1431 ln n`) Formally Verified Bound

Reproduces and strengthens Applegate & Lagarias (2003), reducing their `350,688,758`-leaf tree to
a `127,020`-leaf coarse-landing multi-scale certificate verified inside Lean 4 (`native_decide`).
-/

namespace CollatzStoppingTime

/-- Every coprime residue `r < 3^3` in `phi_14_29` is at most `26`. -/
theorem phi_14_29_maxPhi : ∀ r, r < 3 ^ 3 → r % 3 ≠ 0 → phiVal phi_14_29 r ≤ 26 := by
  have h :
      allBelow (3 ^ 3)
        (fun r => if r % 3 ≠ 0 then decide (phiVal phi_14_29 r ≤ 26) else true) = true := by
    decide
  rw [allBelow_iff] at h
  intro r hr hr3
  have h1 := h r hr
  simpa [hr3] using h1

/-- Pure-kernel anchor check for `p/q = 14/29` using `a0 = 31` (`k0 = 67`, `e0 = 39`, margin `+123`). -/
theorem phi_14_29_anchor :
    (14 : ℤ) * (67 : ℤ) + (26 : Int) ≤
      (29 : ℤ) * (39 : ℤ) + phiVal phi_14_29 (31 % 3 ^ 3) := by
  decide

set_option linter.style.native false in
/-- Machine-checked DP + pruned-DFS verification of `phi_14_29`. -/
theorem verify_14_29 :
    verifyCoarseAll 14 29 3 phi_14_29 12 12 26 46 = true := by
  native_decide

theorem denom_14_29 : (14 : ℝ) * Real.log 3 < (29 : ℝ) * Real.log 2 := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  linarith

theorem const_14_29 :
    (6.1431 : ℝ) ≤ (29 : ℝ) / ((29 : ℝ) * Real.log 2 - (14 : ℝ) * Real.log 3) := by
  have h2 := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  rw [le_div_iff₀ (sub_pos.mpr denom_14_29)]
  linarith

/-- Applegate–Lagarias theorem (`14/29`, explicit constant `6.1431`):
infinitely many positive integers `n` satisfy `σ_∞(n) ≥ 6.1431 ln n`. -/
theorem applegate_lagarias_bound :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1,
      ReachesOneIn n k ∧ (6.1431 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ) :=
  infinitely_many_of_verifyCoarseAll
    (hw := by decide)
    (ha05 := by decide)
    (ha03 := by decide)
    reachesOneIn_31
    onesCount_31
    (hk0 := by decide)
    phi_14_29_maxPhi
    phi_14_29_anchor
    verify_14_29
    denom_14_29
    const_14_29

end CollatzStoppingTime
