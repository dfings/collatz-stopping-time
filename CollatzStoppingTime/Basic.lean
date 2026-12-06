/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Collatz Stopping Time: Basic Definitions and Bounds

Core definitions for the compressed Collatz (`3x + 1`) map `T`, the odd-step counter `onesCount`,
pure-`ℕ` multiplicative upper/lower bounds, and the real-logarithm stopping-time lower bound.
-/

namespace CollatzStoppingTime

/-- Compressed Collatz (3x + 1) map: `n / 2` if even, `(3 * n + 1) / 2` if odd. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd ("1") steps in the first `k` iterations of `T` starting from `n`. -/
def onesCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => onesCount n k + if T^[k] n % 2 = 1 then 1 else 0

lemma onesCount_add (n k s : ℕ) :
    onesCount n (k + s) = onesCount n k + onesCount (T^[k] n) s := by
  induction s with
  | zero => simp [onesCount]
  | succ s ih =>
    rw [← Nat.add_assoc, onesCount, onesCount, ih, Nat.add_comm k s, Function.iterate_add_apply]
    omega

/-- Exact total stopping time predicate: `n` reaches `1` in `k` steps of `T` and not earlier. -/
def ReachesOneIn (n k : ℕ) : Prop :=
  T^[k] n = 1 ∧ ∀ j < k, T^[j] n ≠ 1

instance (n k : ℕ) : Decidable (ReachesOneIn n k) :=
  inferInstanceAs (Decidable (T^[k] n = 1 ∧ ∀ j < k, T^[j] n ≠ 1))

/-- Linear-time boolean checker for `ReachesOneIn`. -/
def reachesOneAux : ℕ → ℕ → Bool
  | x, 0 => x == 1
  | x, k + 1 => (x != 1) && reachesOneAux (T x) k

lemma reachesOneAux_sound (x k : ℕ) (h : reachesOneAux x k = true) :
    ReachesOneIn x k := by
  induction k generalizing x with
  | zero =>
    simp only [reachesOneAux, beq_iff_eq] at h
    refine ⟨by simpa using h, fun j hj => by omega⟩
  | succ k ih =>
    simp only [reachesOneAux, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hx1, hrest⟩ := h
    obtain ⟨hreach, hlt⟩ := ih (T x) hrest
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact hreach
    · intro j hj
      cases j with
      | zero => simpa using hx1
      | succ j' =>
        rw [Function.iterate_succ_apply]
        exact hlt j' (Nat.lt_of_succ_lt_succ hj)

/-- Linear-time `onesCount` evaluator for concrete verification. -/
def onesCountAux (acc : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => acc
  | x, k + 1 => onesCountAux (acc + if x % 2 = 1 then 1 else 0) (T x) k

lemma onesCountAux_eq (acc x k : ℕ) :
    onesCountAux acc x k = acc + onesCount x k := by
  induction k generalizing acc x with
  | zero => simp [onesCountAux, onesCount]
  | succ k ih =>
    rw [onesCountAux, ih]
    have h1 : onesCount x (k + 1) = onesCount x 1 + onesCount (T x) k := by
      simpa [Nat.add_comm, Function.iterate_one] using onesCount_add x 1 k
    have h2 : onesCount x 1 = if x % 2 = 1 then 1 else 0 := by
      by_cases hx : x % 2 = 1 <;> simp [onesCount, hx]
    omega

private lemma two_mul_T_even {x : ℕ} (hx : x % 2 = 0) : 2 * T x = x := by
  simp [T, hx]
  omega

private lemma two_mul_T_odd {x : ℕ} (hx : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  simp [T, hx]
  omega

/-- Lower multiplicative bound along `k` steps of `T`: `3^e * n ≤ 2^k * T^[k] n`. -/
theorem two_pow_mul_iter_ge (n k : ℕ) :
    3 ^ onesCount n k * n ≤ 2 ^ k * T^[k] n := by
  induction k with
  | zero => simp [onesCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply', onesCount]
    set x := T^[k] n
    by_cases hx : x % 2 = 0
    · have hx1 : x % 2 ≠ 1 := by omega
      simp only [hx1, ↓reduceIte, Nat.add_zero]
      have hT : 2 * T x = x := two_mul_T_even hx
      calc
        3 ^ onesCount n k * n ≤ 2 ^ k * x := ih
        _ = 2 ^ k * (2 * T x) := by rw [hT]
        _ = 2 ^ (k + 1) * T x := by ring
    · have hx1 : x % 2 = 1 := by omega
      simp only [hx1, ↓reduceIte]
      have hT : 2 * T x = 3 * x + 1 := two_mul_T_odd hx1
      calc
        3 ^ (onesCount n k + 1) * n = 3 * (3 ^ onesCount n k * n) := by ring
        _ ≤ 3 * (2 ^ k * x) := Nat.mul_le_mul_left 3 ih
        _ = 2 ^ k * (3 * x) := by ring
        _ ≤ 2 ^ k * (2 * T x) := Nat.mul_le_mul_left (2 ^ k) (by omega)
        _ = 2 ^ (k + 1) * T x := by ring

/-- Upper multiplicative bound along `k` steps of `T` when all visited terms are `≥ 5`. -/
theorem five_pow_mul_iter_le (n k : ℕ) (h5 : ∀ j < k, 5 ≤ T^[j] n) :
    5 ^ onesCount n k * 2 ^ k * T^[k] n ≤ 16 ^ onesCount n k * n := by
  induction k with
  | zero => simp [onesCount]
  | succ k ih =>
    have h5k : ∀ j < k, 5 ≤ T^[j] n := fun j hj => h5 j (Nat.lt_succ_of_lt hj)
    have ih' := ih h5k
    have hx5 : 5 ≤ T^[k] n := h5 k (Nat.lt_succ_self k)
    rw [Function.iterate_succ_apply', onesCount]
    set x := T^[k] n
    by_cases hx : x % 2 = 0
    · have hx1 : x % 2 ≠ 1 := by omega
      simp only [hx1, ↓reduceIte, Nat.add_zero]
      have hT : 2 * T x = x := two_mul_T_even hx
      calc
        5 ^ onesCount n k * 2 ^ (k + 1) * T x
            = 5 ^ onesCount n k * 2 ^ k * (2 * T x) := by ring
        _ = 5 ^ onesCount n k * 2 ^ k * x := by rw [hT]
        _ ≤ 16 ^ onesCount n k * n := ih'
    · have hx1 : x % 2 = 1 := by omega
      simp only [hx1, ↓reduceIte]
      have hT : 2 * T x = 3 * x + 1 := two_mul_T_odd hx1
      have hstep : 5 * (2 * T x) ≤ 16 * x := by omega
      calc
        5 ^ (onesCount n k + 1) * 2 ^ (k + 1) * T x
            = 5 ^ onesCount n k * 2 ^ k * (5 * (2 * T x)) := by ring
        _ ≤ 5 ^ onesCount n k * 2 ^ k * (16 * x) :=
            Nat.mul_le_mul_left (5 ^ onesCount n k * 2 ^ k) hstep
        _ = 16 * (5 ^ onesCount n k * 2 ^ k * x) := by ring
        _ ≤ 16 * (16 ^ onesCount n k * n) := Nat.mul_le_mul_left 16 ih'
        _ = 16 ^ (onesCount n k + 1) * n := by ring

/-- Strict backward growth criterion for a valid path from `a'` to `a`. -/
theorem strict_growth_of_path {a a' k : ℕ} (ha : 1 ≤ a) (hreach : T^[k] a' = a)
    (h5 : ∀ j < k, 5 ≤ T^[j] a')
    (hgrow : 16 ^ onesCount a' k < 5 ^ onesCount a' k * 2 ^ k) :
    a < a' := by
  have h1 : 16 ^ onesCount a' k * a < 5 ^ onesCount a' k * 2 ^ k * a :=
    Nat.mul_lt_mul_of_pos_right hgrow (by omega)
  have h2 : 5 ^ onesCount a' k * 2 ^ k * a ≤ 16 ^ onesCount a' k * a' := by
    rw [← hreach]
    exact five_pow_mul_iter_le a' k h5
  have h3 : 16 ^ onesCount a' k * a < 16 ^ onesCount a' k * a' := lt_of_lt_of_le h1 h2
  exact Nat.lt_of_mul_lt_mul_left h3

/-- Real-logarithm lower bound on stopping time from a ones-ratio `p / q`. -/
theorem stopping_time_lower_bound {n k p q : ℕ} (hn : 1 ≤ n) (hreach : T^[k] n = 1)
    (hratio : p * k ≤ q * onesCount n k)
    (hdenom : (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2) :
    ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) * Real.log (n : ℝ) ≤ (k : ℝ) := by
  set e := onesCount n k
  have hnat : 3 ^ e * n ≤ 2 ^ k := by
    have h := two_pow_mul_iter_ge n k
    rw [hreach, Nat.mul_one] at h
    exact h
  have hreal : (3 : ℝ) ^ e * (n : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hnat
  have hpos : 0 < (3 : ℝ) ^ e * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hlog : Real.log ((3 : ℝ) ^ e * (n : ℝ)) ≤ Real.log ((2 : ℝ) ^ k) :=
    Real.log_le_log hpos hreal
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Real.log_mul (by positivity) hn_ne, Real.log_pow, Real.log_pow] at hlog
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hratio_real : (p : ℝ) * (k : ℝ) ≤ (q : ℝ) * (e : ℝ) := by exact_mod_cast hratio
  have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hmul_log3 : (p : ℝ) * (k : ℝ) * Real.log 3 ≤ (q : ℝ) * (e : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_right hratio_real hlog3_nonneg
  have hq_log : (q : ℝ) * ((e : ℝ) * Real.log 3 + Real.log (n : ℝ)) ≤
      (q : ℝ) * ((k : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hlog hq_nonneg
  have hcombined : (q : ℝ) * Real.log (n : ℝ) ≤
      (k : ℝ) * ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3) := by
    linarith
  have hden_pos : 0 < (q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3 := sub_pos.mpr hdenom
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-- Verified base anchor `a_0 = 31` (`31 % 3 = 1`, `31 ≥ 5`, `onesCount 31 67 = 39`). -/
theorem reachesOneIn_31 : ReachesOneIn 31 67 :=
  reachesOneAux_sound 31 67 (by decide)

theorem onesCount_31 : onesCount 31 67 = 39 := by
  have h : onesCountAux 0 31 67 = 39 := by decide
  rw [onesCountAux_eq, Nat.zero_add] at h
  exact h

end CollatzStoppingTime
