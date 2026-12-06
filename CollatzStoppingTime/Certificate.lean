/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzStoppingTime.Basic

/-!
# Collatz Stopping Time: Pruned-Tree Certificates

Formalization of Applegate–Lagarias backward-tree certificates modulo powers of `3`,
showing that any valid finite `CertPair p q` yields infinitely many positive integers `n`
whose total stopping time `k` satisfies `p * k ≤ q * onesCount n k` and the corresponding
logarithmic lower bound.
-/

namespace CollatzStoppingTime

/-- Backward step in the compressed Collatz tree. -/
inductive Step where
  | even
  | odd
  deriving DecidableEq, Repr

/-- Apply a single backward step to `a`. -/
def applyStep (s : Step) (a : ℕ) : ℕ :=
  match s with
  | .even => 2 * a
  | .odd => (2 * a - 1) / 3

/-- Apply a list of backward steps from left to right. -/
def applyPath : List Step → ℕ → ℕ
  | [], a => a
  | s :: rest, a => applyPath rest (applyStep s a)

/-- Count the number of `.odd` backward steps in a path. -/
def oddCount : List Step → ℕ
  | [] => 0
  | .even :: rest => oddCount rest
  | .odd :: rest => oddCount rest + 1

/-- Symbolic checker for a backward path starting at residue `r` modulo `3^d`. -/
def simPath (r d : ℕ) : List Step → Bool
  | [] => true
  | .even :: rest =>
    if d = 0 then false
    else simPath ((2 * r) % 3 ^ d) d rest
  | .odd :: rest =>
    if d < 2 then false
    else if r % 3 ≠ 2 then false
    else
      let r' := ((2 * r - 1) / 3) % 3 ^ (d - 1)
      if r' % 3 = 0 then false
      else simPath r' (d - 1) rest

lemma step_even_ok {a r d : ℕ} (ha5 : 5 ≤ a) (ha3 : a % 3 ≠ 0) (hd : 1 ≤ d)
    (hmod : a % 3 ^ d = r) :
    let b := applyStep .even a
    5 ≤ b ∧ b % 3 ≠ 0 ∧ b % 2 = 0 ∧ T b = a ∧ b % 3 ^ d = (2 * r) % 3 ^ d := by
  dsimp [applyStep]
  have _ := hd
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · simp [T]
  · simp [Nat.mul_mod, hmod]

lemma step_odd_ok {a r d : ℕ} (ha5 : 5 ≤ a) (hd : 2 ≤ d) (hmod : a % 3 ^ d = r)
    (hr3 : r % 3 = 2) (hr'3 : (((2 * r - 1) / 3) % 3 ^ (d - 1)) % 3 ≠ 0) :
    let b := applyStep .odd a
    5 ≤ b ∧ b % 3 ≠ 0 ∧ b % 2 = 1 ∧ T b = a ∧
      b % 3 ^ (d - 1) = ((2 * r - 1) / 3) % 3 ^ (d - 1) := by
  dsimp [applyStep]
  set b := (2 * a - 1) / 3
  set r' := ((2 * r - 1) / 3) % 3 ^ (d - 1)
  have h3dvd : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
  have ha3 : a % 3 = 2 := by
    have h := Nat.mod_mod_of_dvd a h3dvd
    omega
  have h3b : 3 * b = 2 * a - 1 := by omega
  have hdiv : a = r + 3 ^ d * (a / 3 ^ d) := by
    rw [← hmod]
    exact (Nat.mod_add_div a (3 ^ d)).symm
  have hpow : 3 ^ d = 3 * 3 ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h3r' : 3 * ((2 * r - 1) / 3) = 2 * r - 1 := by omega
  have hb_mul : 3 * b = 3 * ((2 * r - 1) / 3 + 2 * (a / 3 ^ d) * 3 ^ (d - 1)) := by
    calc
      3 * b = 2 * a - 1 := h3b
      _ = 2 * (r + 3 ^ d * (a / 3 ^ d)) - 1 := by nth_rw 1 [hdiv]
      _ = 2 * r - 1 + 2 * (3 ^ d * (a / 3 ^ d)) := by omega
      _ = 3 * ((2 * r - 1) / 3) + 2 * ((3 * 3 ^ (d - 1)) * (a / 3 ^ d)) := by rw [h3r', hpow]
      _ = 3 * ((2 * r - 1) / 3 + 2 * (a / 3 ^ d) * 3 ^ (d - 1)) := by ring
  have hb_eq : b = (2 * r - 1) / 3 + 2 * (a / 3 ^ d) * 3 ^ (d - 1) :=
    Nat.eq_of_mul_eq_mul_left (by decide) hb_mul
  have hb_mod : b % 3 ^ (d - 1) = r' := by
    rw [hb_eq, Nat.add_mul_mod_self_right]
  have h3dvd' : 3 ∣ 3 ^ (d - 1) := dvd_pow_self 3 (by omega)
  have hb3 : b % 3 ≠ 0 := by
    have h := Nat.mod_mod_of_dvd b h3dvd'
    rw [hb_mod] at h
    omega
  have ha8 : 8 ≤ a := by
    by_contra hlt
    have ha_eq : a = 5 := by omega
    have hb_eq3 : b = 3 := by omega
    rw [hb_eq3] at hb3
    exact hb3 rfl
  have hb5 : 5 ≤ b := by omega
  have hb2 : b % 2 = 1 := by omega
  have hTb : T b = a := by
    simp [T, hb2]
    omega
  exact ⟨hb5, hb3, hb2, hTb, hb_mod⟩

/-- Soundness of `simPath`: any path accepted by `simPath r d` produces a valid backward orbit. -/
theorem simPath_sound {path : List Step} {r d a : ℕ}
    (hsim : simPath r d path = true) (ha5 : 5 ≤ a) (ha3 : a % 3 ≠ 0)
    (hd : 1 ≤ d) (hmod : a % 3 ^ d = r) :
    let a' := applyPath path a
    5 ≤ a' ∧ a' % 3 ≠ 0 ∧ T^[path.length] a' = a ∧
      (∀ j < path.length, 5 ≤ T^[j] a') ∧ onesCount a' path.length = oddCount path := by
  induction path generalizing r d a with
  | nil =>
    simp only [applyPath, oddCount, onesCount, List.length_nil, Function.iterate_zero, id_eq,
      not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ha5, ha3⟩
  | cons s rest ih =>
    cases s with
    | even =>
      simp only [simPath] at hsim
      have hd0 : d ≠ 0 := by omega
      simp only [hd0, ↓reduceIte] at hsim
      obtain ⟨hb5, hb3, hb2, hTb, hbmod⟩ := step_even_ok ha5 ha3 hd hmod
      obtain ⟨ha'5, ha'3, hreach, h5, hones⟩ := ih hsim hb5 hb3 hd hbmod
      set b := applyStep .even a
      set a' := applyPath rest b
      refine ⟨ha'5, ha'3, ?_, ?_, ?_⟩
      · simp only [applyPath, List.length_cons]
        rw [Function.iterate_succ_apply', hreach, hTb]
      · intro j hj
        simp only [List.length_cons] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact h5 j hj'
        · change 5 ≤ T^[rest.length] a'
          rw [hreach]
          exact hb5
      · simp only [applyPath, List.length_cons, oddCount, onesCount]
        change onesCount a' rest.length +
            (if T^[rest.length] a' % 2 = 1 then 1 else 0) = oddCount rest
        rw [hreach, hones]
        have hb2' : b % 2 ≠ 1 := by omega
        simp [hb2']
    | odd =>
      simp only [simPath] at hsim
      by_cases hd2 : d < 2
      · simp [hd2] at hsim
      by_cases hr3 : r % 3 ≠ 2
      · simp [hd2, hr3] at hsim
      set r' := ((2 * r - 1) / 3) % 3 ^ (d - 1)
      by_cases hr'3 : r' % 3 = 0
      · simp [hd2, hr3, hr'3] at hsim
      simp only [hd2, hr3, hr'3, ↓reduceIte] at hsim
      obtain ⟨hb5, hb3, hb2, hTb, hbmod⟩ :=
        step_odd_ok ha5 (by omega) hmod (by omega) hr'3
      obtain ⟨ha'5, ha'3, hreach, h5, hones⟩ := ih hsim hb5 hb3 (by omega) hbmod
      set b := applyStep .odd a
      set a' := applyPath rest b
      refine ⟨ha'5, ha'3, ?_, ?_, ?_⟩
      · simp only [applyPath, List.length_cons]
        rw [Function.iterate_succ_apply', hreach, hTb]
      · intro j hj
        simp only [List.length_cons] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact h5 j hj'
        · change 5 ≤ T^[rest.length] a'
          rw [hreach]
          exact hb5
      · simp only [applyPath, List.length_cons, oddCount, onesCount]
        change onesCount a' rest.length +
            (if T^[rest.length] a' % 2 = 1 then 1 else 0) = oddCount rest + 1
        rw [hreach, hones, hb2]
        simp

/-- Decision-tree certificate covering a residue class modulo `3^d`. -/
inductive CertTree where
  | leaf (path : List Step)
  | split (c0 c1 c2 : CertTree)
  deriving Repr

/-- Check that a leaf path is valid at `(r, d)`, has length `≥ 1`, achieves ratio `≥ p / q`,
and strictly grows (`16^e < 5^e * 2^k`). -/
def checkLeaf (p q r d : ℕ) (path : List Step) : Bool :=
  let k := path.length
  let e := oddCount path
  simPath r d path && (1 ≤ k) && (p * k ≤ q * e) && (16 ^ e < 5 ^ e * 2 ^ k)

/-- Recursively check a decision-tree certificate starting at residue `r` modulo `3^d`. -/
def checkTree (p q r d : ℕ) : CertTree → Bool
  | .leaf path => checkLeaf p q r d path
  | .split c0 c1 c2 =>
    let step := 3 ^ d
    checkTree p q r (d + 1) c0 &&
    checkTree p q (r + step) (d + 1) c1 &&
    checkTree p q (r + 2 * step) (d + 1) c2

/-- Pair of certificates covering `a ≡ 1 (mod 3)` and `a ≡ 2 (mod 3)`. -/
structure CertPair (p q : ℕ) where
  t1 : CertTree
  t2 : CertTree
  valid1 : checkTree p q 1 1 t1 = true
  valid2 : checkTree p q 2 1 t2 = true

lemma mod_pow_succ_decomp (a d : ℕ) :
    a % 3 ^ (d + 1) = a % 3 ^ d + 3 ^ d * ((a / 3 ^ d) % 3) := by
  set M := 3 ^ d
  have hM_pos : 0 < M := pow_pos (by decide) d
  have hpow : 3 ^ (d + 1) = M * 3 := by ring
  have h1 : a = M * (3 * ((a / M) / 3) + (a / M) % 3) + a % M := by
    conv_lhs => rw [← Nat.div_add_mod a M, ← Nat.div_add_mod (a / M) 3]
  have hlt : a % M + M * ((a / M) % 3) < M * 3 := by
    have hm1 : a % M < M := Nat.mod_lt a hM_pos
    have hm2 : (a / M) % 3 < 3 := Nat.mod_lt (a / M) (by decide)
    nlinarith
  have h2 : a = (M * 3) * ((a / M) / 3) + (a % M + M * ((a / M) % 3)) := by
    nth_rw 1 [h1]
    ring
  rw [hpow]
  conv_lhs => rw [h2]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Soundness of `checkTree`: yields a strictly larger `a'` mapping to `a` with ratio `≥ p / q`. -/
theorem checkTree_sound {p q r d a : ℕ} {t : CertTree}
    (hcheck : checkTree p q r d t = true) (ha5 : 5 ≤ a) (ha3 : a % 3 ≠ 0)
    (hd : 1 ≤ d) (hmod : a % 3 ^ d = r) :
    ∃ a' k : ℕ,
      a < a' ∧ 5 ≤ a' ∧ a' % 3 ≠ 0 ∧ 1 ≤ k ∧
      T^[k] a' = a ∧ (∀ j < k, 5 ≤ T^[j] a') ∧ p * k ≤ q * onesCount a' k := by
  induction t generalizing r d with
  | leaf path =>
    simp only [checkTree, checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hsim, hk1⟩, hratio⟩, hgrow⟩ := hcheck
    obtain ⟨ha'5, ha'3, hreach, h5, hones⟩ := simPath_sound hsim ha5 ha3 hd hmod
    set a' := applyPath path a
    set k := path.length
    have hgrow' : 16 ^ onesCount a' k < 5 ^ onesCount a' k * 2 ^ k := by
      rw [hones]
      exact hgrow
    have hlt : a < a' := strict_growth_of_path (by omega) hreach h5 hgrow'
    have hratio' : p * k ≤ q * onesCount a' k := by
      rw [hones]
      exact hratio
    exact ⟨a', k, hlt, ha'5, ha'3, hk1, hreach, h5, hratio'⟩
  | split c0 c1 c2 ih0 ih1 ih2 =>
    simp only [checkTree, Bool.and_eq_true] at hcheck
    obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hcheck
    have hdecomp := mod_pow_succ_decomp a d
    rw [hmod] at hdecomp
    set q3 := (a / 3 ^ d) % 3
    have hdecomp' : a % 3 ^ (d + 1) = r + 3 ^ d * q3 := hdecomp
    have hq3_lt : q3 < 3 := Nat.mod_lt (a / 3 ^ d) (by decide)
    rcases (by omega : q3 = 0 ∨ q3 = 1 ∨ q3 = 2) with hq0 | hq1 | hq2
    · have hmod' : a % 3 ^ (d + 1) = r := by rw [hq0] at hdecomp'; simpa using hdecomp'
      exact ih0 hc0 (by omega) hmod'
    · have hmod' : a % 3 ^ (d + 1) = r + 3 ^ d := by rw [hq1] at hdecomp'; simpa using hdecomp'
      exact ih1 hc1 (by omega) hmod'
    · have hmod' : a % 3 ^ (d + 1) = r + 2 * 3 ^ d := by
        rw [hq2] at hdecomp'
        simpa [Nat.mul_comm] using hdecomp'
      exact ih2 hc2 (by omega) hmod'

/-- One backward step using a valid `CertPair p q`. -/
theorem certPair_step {p q a : ℕ} (cert : CertPair p q)
    (ha5 : 5 ≤ a) (ha3 : a % 3 ≠ 0) :
    ∃ a' k : ℕ,
      a < a' ∧ 5 ≤ a' ∧ a' % 3 ≠ 0 ∧ 1 ≤ k ∧
      T^[k] a' = a ∧ (∀ j < k, 5 ≤ T^[j] a') ∧ p * k ≤ q * onesCount a' k := by
  have ha_mod : a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases ha_mod with h1 | h2
  · exact checkTree_sound cert.valid1 ha5 ha3 (by decide) (by simp [h1])
  · exact checkTree_sound cert.valid2 ha5 ha3 (by decide) (by simp [h2])

lemma reachesOneIn_compose {a a' s k : ℕ} (hreach_s : T^[s] a' = a)
    (h5 : ∀ j < s, 5 ≤ T^[j] a') (hreach_a : ReachesOneIn a k) :
    ReachesOneIn a' (s + k) := by
  obtain ⟨hreach_k, hlt_k⟩ := hreach_a
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm s k, Function.iterate_add_apply, hreach_s, hreach_k]
  · intro j hj
    by_cases hjs : j < s
    · have h5j := h5 j hjs
      omega
    · have hjk : j - s < k := by omega
      have hj_eq : j = (j - s) + s := by omega
      rw [hj_eq, Function.iterate_add_apply, hreach_s]
      exact hlt_k (j - s) hjk

/-- Any valid `CertPair p q` yields infinitely many integers reaching `1`
with ones-ratio `≥ p / q`. -/
theorem infinitely_many_high_ones_ratio {p q : ℕ} (cert : CertPair p q)
    (hanchor : p * 67 ≤ q * 39) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1, ReachesOneIn n k ∧ p * k ≤ q * onesCount n k := by
  have hinv : ∀ N : ℕ, ∃ n ≥ N, 5 ≤ n ∧ n % 3 ≠ 0 ∧
      ∃ k ≥ 1, ReachesOneIn n k ∧ p * k ≤ q * onesCount n k := by
    intro N
    induction N with
    | zero =>
      refine ⟨31, by omega, by omega, by omega, 67, by omega, reachesOneIn_31, ?_⟩
      rw [onesCount_31]
      exact hanchor
    | succ N ih =>
      obtain ⟨n, hnN, hn5, hn3, k, hk1, hreach_n, hratio_n⟩ := ih
      obtain ⟨n', s, hlt, hn'5, hn'3, hs1, hreach_s, h5_s, hratio_s⟩ :=
        certPair_step cert hn5 hn3
      refine ⟨n', by omega, hn'5, hn'3, s + k, by omega,
        reachesOneIn_compose hreach_s h5_s hreach_n, ?_⟩
      rw [onesCount_add n' s k, hreach_s, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add hratio_s hratio_n
  intro N
  obtain ⟨n, hnN, _, _, k, hk1, hreach, hratio⟩ := hinv N
  exact ⟨n, hnN, k, hk1, hreach, hratio⟩

/-- Any valid `CertPair p q` yields infinitely many integers with stopping time
`≥ (q / (q * log 2 - p * log 3)) * log n`. -/
theorem infinitely_many_long_stopping_time {p q : ℕ} (cert : CertPair p q)
    (hanchor : p * 67 ≤ q * 39)
    (hdenom : (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1, ReachesOneIn n k ∧
      ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) * Real.log (n : ℝ) ≤ (k : ℝ) := by
  intro N
  obtain ⟨n, hnN, k, hk1, hreach, hratio⟩ := infinitely_many_high_ones_ratio cert hanchor N
  have hn1 : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    have hz : ∀ m : ℕ, T^[m] 0 = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => simp [Function.iterate_succ_apply', ihm, T]
    have h1 := hreach.1
    rw [hz] at h1
    omega
  exact ⟨n, hnN, k, hk1, hreach, stopping_time_lower_bound hn1 hreach.1 hratio hdenom⟩

end CollatzStoppingTime
