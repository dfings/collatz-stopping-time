/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzStoppingTime.Certificate
import CollatzVerifierCore
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Collatz Stopping Time: Multi-Scale Coarse Potential Theory

Pure-kernel formalization of the Coarse-Landing Multi-Scale Potential Theorem:
- `simPathEnd`: symbolic backward evaluator returning the exit residue and depth `(r_end, d_end)`.
- `ValidCoarseTable` / `computeCoarse` / `checkCoarseTable`: multi-scale minima for early exit at
  depths `1 ≤ d ≤ w`.
- `infinitely_many_high_ones_ratio_of_potential` and `infinitely_many_explicit_const_of_potential`:
  telescoping potential steps from an anchor witness yield infinitely many convergent integers `n`
  with stopping time `σ_∞(n) ≥ c * log n`.
-/

namespace CollatzStoppingTime

/-- Symbolic checker for a backward path starting at residue `r` modulo `3^d`,
returning the terminal residue and depth `(r_end, d_end)` if valid. -/
def simPathEnd (r d : ℕ) : List Step → Option (ℕ × ℕ)
  | [] => some (r, d)
  | .even :: rest =>
    if d = 0 then none
    else simPathEnd ((2 * r) % 3 ^ d) d rest
  | .odd :: rest =>
    if d < 2 then none
    else if r % 3 ≠ 2 then none
    else
      let r' := ((2 * r - 1) / 3) % 3 ^ (d - 1)
      if r' % 3 = 0 then none
      else simPathEnd r' (d - 1) rest

/-- Soundness of `simPathEnd`: any valid path yields a backward orbit ending at `(r_end, d_end)`. -/
theorem simPathEnd_sound {path : List Step} {r d r_end d_end a : ℕ}
    (hsim : simPathEnd r d path = some (r_end, d_end))
    (ha5 : 5 ≤ a) (ha3 : a % 3 ≠ 0) (hd : 1 ≤ d) (hmod : a % 3 ^ d = r) :
    let a' := applyPath path a
    5 ≤ a' ∧ a' % 3 ≠ 0 ∧ 1 ≤ d_end ∧ a' % 3 ^ d_end = r_end ∧
      T^[path.length] a' = a ∧ (∀ j < path.length, 5 ≤ T^[j] a') ∧
      onesCount a' path.length = oddCount path := by
  induction path generalizing r d a with
  | nil =>
    simp only [simPathEnd, Option.some.injEq, Prod.mk.injEq] at hsim
    obtain ⟨rfl, rfl⟩ := hsim
    simp only [applyPath, oddCount, onesCount, List.length_nil, Function.iterate_zero, id_eq,
      not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ha5, ha3, hd, hmod⟩
  | cons s rest ih =>
    cases s with
    | even =>
      simp only [simPathEnd] at hsim
      have hd0 : d ≠ 0 := by omega
      simp only [hd0, ↓reduceIte] at hsim
      obtain ⟨hb5, hb3, hb2, hTb, hbmod⟩ := step_even_ok ha5 ha3 hd hmod
      obtain ⟨ha'5, ha'3, hd_end, hmod_end, hreach, h5, hones⟩ := ih hsim hb5 hb3 hd hbmod
      set b := applyStep .even a
      set a' := applyPath rest b
      refine ⟨ha'5, ha'3, hd_end, hmod_end, ?_, ?_, ?_⟩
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
      simp only [simPathEnd] at hsim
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
      obtain ⟨ha'5, ha'3, hd_end, hmod_end, hreach, h5, hones⟩ := ih hsim hb5 hb3 (by omega) hbmod
      set b := applyStep .odd a
      set a' := applyPath rest b
      refine ⟨ha'5, ha'3, hd_end, hmod_end, ?_, ?_, ?_⟩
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

/-- Multi-scale coarse potential lookup at `(d, r)`:
uses `coarse[d][r]` when `d ≤ w`, and projects modulo `3^w` when `d > w`. -/
def phiAt (w : ℕ) (phi : Array Int) (coarse : Array (Array Int)) (d r : ℕ) : Int :=
  if d ≤ w then phiVal (coarse.getD d #[]) r else phiVal phi (r % 3 ^ w)

/-- Validity condition for a coarse potential table `coarse[1..w]` bounding `phi`. -/
def ValidCoarseTable (w : ℕ) (phi : Array Int) (coarse : Array (Array Int)) : Prop :=
  phi.size = 3 ^ w ∧
  coarse.size = w + 1 ∧
  (∀ r, r < 3 ^ w → r % 3 ≠ 0 → phiVal (coarse.getD w #[]) r ≤ phiVal phi r) ∧
  (∀ d, 1 ≤ d → d < w → ∀ r, r < 3 ^ d → r % 3 ≠ 0 →
    phiVal (coarse.getD d #[]) r ≤ phiVal (coarse.getD (d + 1) #[]) r ∧
    phiVal (coarse.getD d #[]) r ≤ phiVal (coarse.getD (d + 1) #[]) (r + 3 ^ d) ∧
    phiVal (coarse.getD d #[]) r ≤ phiVal (coarse.getD (d + 1) #[]) (r + 2 * 3 ^ d))

private lemma mod_pow_coprime_lt {b d : ℕ} (hb3 : b % 3 ≠ 0) (hd : 1 ≤ d) :
    b % 3 ^ d < 3 ^ d ∧ (b % 3 ^ d) % 3 ≠ 0 := by
  have hpow : 0 < 3 ^ d := pow_pos (by decide) d
  have hlt : b % 3 ^ d < 3 ^ d := Nat.mod_lt b hpow
  have h3dvd : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
  have hmod3 : (b % 3 ^ d) % 3 = b % 3 := Nat.mod_mod_of_dvd b h3dvd
  exact ⟨hlt, by omega⟩

/-- Every valid coarse layer `d` (`1 ≤ d ≤ w`) lower-bounds `phi` on all mod-`3^w` lifts. -/
theorem coarseTable_le_phi {w d b : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    (hvalid : ValidCoarseTable w phi coarse) (hd1 : 1 ≤ d) (hdw : d ≤ w) (hb3 : b % 3 ≠ 0) :
    phiVal (coarse.getD d #[]) (b % 3 ^ d) ≤ phiVal phi (b % 3 ^ w) := by
  obtain ⟨_, _, htop, hstep⟩ := hvalid
  suffices h : ∀ k d, 1 ≤ d → d + k = w →
      phiVal (coarse.getD d #[]) (b % 3 ^ d) ≤ phiVal phi (b % 3 ^ w) from
    h (w - d) d hd1 (Nat.add_sub_of_le hdw)
  intro k
  induction k with
  | zero =>
    intro d hd1 hdw_eq
    have hd_eq : d = w := by omega
    subst hd_eq
    obtain ⟨hlt, hcop⟩ := mod_pow_coprime_lt hb3 hd1
    exact htop (b % 3 ^ d) hlt hcop
  | succ k ih =>
    intro d hd1 hdk
    have hdw_lt : d < w := by omega
    obtain ⟨hlt, hcop⟩ := mod_pow_coprime_lt hb3 hd1
    have htri := hstep d hd1 hdw_lt (b % 3 ^ d) hlt hcop
    have hdecomp := mod_pow_succ_decomp b d
    set q3 := (b / 3 ^ d) % 3
    have hq3 : q3 = 0 ∨ q3 = 1 ∨ q3 = 2 := by
      have := Nat.mod_lt (b / 3 ^ d) (by decide : 0 < 3)
      omega
    have hcur : phiVal (coarse.getD d #[]) (b % 3 ^ d) ≤
        phiVal (coarse.getD (d + 1) #[]) (b % 3 ^ (d + 1)) := by
      rcases hq3 with h0 | h1 | h2
      · rw [hdecomp, h0, Nat.mul_zero, Nat.add_zero]
        exact htri.1
      · rw [hdecomp, h1, Nat.mul_one]
        exact htri.2.1
      · rw [hdecomp, h2, Nat.mul_comm (3 ^ d) 2]
        exact htri.2.2
    exact le_trans hcur (ih (d + 1) (by omega) (by omega))

/-- For any `b` coprime to `3` and any `1 ≤ d`, `phiAt w phi coarse d (b % 3^d) ≤ phi (b % 3^w)`. -/
theorem phiAt_le_phi {w d b : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    (hvalid : ValidCoarseTable w phi coarse) (hd : 1 ≤ d) (hb3 : b % 3 ≠ 0) :
    phiAt w phi coarse d (b % 3 ^ d) ≤ phiVal phi (b % 3 ^ w) := by
  unfold phiAt
  by_cases hdw : d ≤ w
  · simp only [hdw, ↓reduceIte]
    exact coarseTable_le_phi hvalid hd hdw hb3
  · simp only [hdw, ↓reduceIte]
    have hdvd : 3 ^ w ∣ 3 ^ d := Nat.pow_dvd_pow 3 (by omega)
    rw [Nat.mod_mod_of_dvd b hdvd]

theorem allBelow_iff (n : ℕ) (f : ℕ → Bool) :
    allBelow n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, fk⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact hk i hi'
      · exact fk
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- Soundness of `checkCoarseTable`. -/
theorem checkCoarseTable_sound {w : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    (h : checkCoarseTable w phi coarse = true) :
    ValidCoarseTable w phi coarse := by
  simp only [checkCoarseTable, Bool.and_eq_true, decide_eq_true_eq, allBelow_iff] at h
  obtain ⟨⟨⟨hsize_phi, hsize_coarse⟩, htop⟩, hstep⟩ := h
  refine ⟨hsize_phi, hsize_coarse, ?_, ?_⟩
  · intro r hr hr3
    have h1 := htop r hr
    simpa [hr3] using h1
  · intro d hd1 hdw r hr hr3
    have h1 := hstep d hdw
    simp only [hd1, ↓reduceIte, allBelow_iff] at h1
    have h2 := h1 r hr
    simpa [hr3, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h2

lemma reachesOneIn_unique {n k1 k2 : ℕ} (h1 : ReachesOneIn n k1) (h2 : ReachesOneIn n k2) :
    k1 = k2 := by
  rcases Nat.lt_trichotomy k1 k2 with hlt | rfl | hgt
  · exact absurd h1.1 (h2.2 k1 hlt)
  · rfl
  · exact absurd h2.1 (h1.2 k2 hgt)

/-- Backward step from `a` achieving potential-adjusted ones-ratio `p / q`. -/
def HasGoodStep (p q w : ℕ) (phi : Array Int) (a : ℕ) : Prop :=
  ∃ a' s : ℕ, 5 ≤ a' ∧ a' % 3 ≠ 0 ∧ 1 ≤ s ∧ T^[s] a' = a ∧
    (∀ j < s, 5 ≤ T^[j] a') ∧
    (p : ℤ) * (s : ℤ) + phiVal phi (a % 3 ^ w) ≤
      (q : ℤ) * (onesCount a' s : ℤ) + phiVal phi (a' % 3 ^ w)

/-- Pure-kernel bridge: `HasGoodStep` on all coprime `a ≥ 5` plus a concrete anchor witness
implies infinitely many integers reaching `1` with ones-ratio `≥ p / q`. -/
theorem infinitely_many_high_ones_ratio_of_potential {p q w a0 k0 e0 : ℕ} {maxPhi : Int}
    {phi : Array Int}
    (hw : 1 ≤ w)
    (ha05 : 5 ≤ a0) (ha03 : a0 % 3 ≠ 0)
    (hreach0 : ReachesOneIn a0 k0) (hones0 : onesCount a0 k0 = e0)
    (hk0 : 1 ≤ k0)
    (hmaxPhi : ∀ r, r < 3 ^ w → r % 3 ≠ 0 → phiVal phi r ≤ maxPhi)
    (hanchor : (p : ℤ) * (k0 : ℤ) + maxPhi ≤
      (q : ℤ) * (e0 : ℤ) + phiVal phi (a0 % 3 ^ w))
    (hstep : ∀ a, 5 ≤ a → a % 3 ≠ 0 → HasGoodStep p q w phi a) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1, ReachesOneIn n k ∧ p * k ≤ q * onesCount n k := by
  let Inv (x : ℕ × ℕ) : Prop :=
    5 ≤ x.1 ∧ x.1 % 3 ≠ 0 ∧ 1 ≤ x.2 ∧ ReachesOneIn x.1 x.2 ∧
      (p : ℤ) * (x.2 : ℤ) + maxPhi ≤ (q : ℤ) * (onesCount x.1 x.2 : ℤ) + phiVal phi (x.1 % 3 ^ w)
  have hbase : Inv (a0, k0) := by
    refine ⟨ha05, ha03, hk0, hreach0, ?_⟩
    simpa [hones0] using hanchor
  have hnext : ∀ x : ℕ × ℕ, Inv x → { x' : ℕ × ℕ // Inv x' ∧ x.2 < x'.2 } := by
    intro x hx
    obtain ⟨ha5, ha3, hk1, hreach, hpot⟩ := hx
    have hg : HasGoodStep p q w phi x.1 := hstep x.1 ha5 ha3
    let a' := Classical.choose hg
    have hg1 : ∃ s, 5 ≤ a' ∧ a' % 3 ≠ 0 ∧ 1 ≤ s ∧ T^[s] a' = x.1 ∧
        (∀ j < s, 5 ≤ T^[j] a') ∧
        (p : ℤ) * (s : ℤ) + phiVal phi (x.1 % 3 ^ w) ≤
          (q : ℤ) * (onesCount a' s : ℤ) + phiVal phi (a' % 3 ^ w) :=
      Classical.choose_spec hg
    let s := Classical.choose hg1
    obtain ⟨ha'5, ha'3, hs1, hTs, h5s, hstep_ineq⟩ := Classical.choose_spec hg1
    refine ⟨(a', s + x.2),
      ⟨ha'5, ha'3, by omega, reachesOneIn_compose hTs h5s hreach, ?_⟩, by omega⟩
    have hones_add : onesCount a' (s + x.2) = onesCount a' s + onesCount x.1 x.2 := by
      rw [onesCount_add a' s x.2, hTs]
    have hcast_k : ((s + x.2 : ℕ) : ℤ) = (s : ℤ) + (x.2 : ℤ) := by omega
    have hcast_e : (onesCount a' (s + x.2) : ℤ) =
        (onesCount a' s : ℤ) + (onesCount x.1 x.2 : ℤ) := by
      rw [hones_add]
      omega
    dsimp only []
    rw [hcast_k, hcast_e]
    linarith
  let chain : ℕ → { x : ℕ × ℕ // Inv x } :=
    Nat.rec ⟨(a0, k0), hbase⟩ (fun _ prev =>
      let res := hnext prev.1 prev.2
      ⟨res.1, res.2.1⟩)
  have hchain_lt : ∀ m : ℕ, (chain m).1.2 < (chain (m + 1)).1.2 := by
    intro m
    exact (hnext (chain m).1 (chain m).2).2.2
  have hstrict : StrictMono (fun m => (chain m).1.2) := strictMono_nat_of_lt_succ hchain_lt
  have hinj : Function.Injective (fun m => (chain m).1.1) := by
    intro m1 m2 heq
    have hr1 : ReachesOneIn (chain m1).1.1 (chain m1).1.2 := (chain m1).2.2.2.2.1
    have hr2 : ReachesOneIn (chain m1).1.1 (chain m2).1.2 := by
      simpa [heq] using (chain m2).2.2.2.2.1
    exact hstrict.injective (reachesOneIn_unique hr1 hr2)
  intro N
  have hcard : ((Finset.range (N + 1)).image (fun m => (chain m).1.1)).card = N + 1 :=
    (Finset.card_image_of_injective (Finset.range (N + 1)) hinj).trans (Finset.card_range (N + 1))
  have hnot_sub : ¬ ((Finset.range (N + 1)).image (fun m => (chain m).1.1) ⊆ Finset.range N) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_range] at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨n, hn_mem, hn_not_lt⟩ := hnot_sub
  rw [Finset.mem_image] at hn_mem
  obtain ⟨m, _, hm_eq⟩ := hn_mem
  rw [Finset.mem_range, not_lt] at hn_not_lt
  subst hm_eq
  obtain ⟨_, ha3, hk1, hreach, hpot⟩ := (chain m).2
  obtain ⟨hlt_w, hcop_w⟩ := mod_pow_coprime_lt ha3 hw
  have hphi_le : phiVal phi ((chain m).1.1 % 3 ^ w) ≤ maxPhi :=
    hmaxPhi ((chain m).1.1 % 3 ^ w) hlt_w hcop_w
  have hratio_int : (p : ℤ) * ((chain m).1.2 : ℤ) ≤
      (q : ℤ) * (onesCount (chain m).1.1 (chain m).1.2 : ℤ) := by
    linarith
  have hratio_nat : p * (chain m).1.2 ≤ q * onesCount (chain m).1.1 (chain m).1.2 := by
    exact_mod_cast hratio_int
  exact ⟨(chain m).1.1, hn_not_lt, (chain m).1.2, hk1, hreach, hratio_nat⟩

/-- Pure-kernel bridge yielding infinitely many `n` with stopping time
`≥ (q / (q log 2 - p log 3)) log n`. -/
theorem infinitely_many_long_stopping_time_of_potential {p q w a0 k0 e0 : ℕ} {maxPhi : Int}
    {phi : Array Int}
    (hw : 1 ≤ w)
    (ha05 : 5 ≤ a0) (ha03 : a0 % 3 ≠ 0)
    (hreach0 : ReachesOneIn a0 k0) (hones0 : onesCount a0 k0 = e0)
    (hk0 : 1 ≤ k0)
    (hmaxPhi : ∀ r, r < 3 ^ w → r % 3 ≠ 0 → phiVal phi r ≤ maxPhi)
    (hanchor : (p : ℤ) * (k0 : ℤ) + maxPhi ≤ (q : ℤ) * (e0 : ℤ) + phiVal phi (a0 % 3 ^ w))
    (hstep : ∀ a, 5 ≤ a → a % 3 ≠ 0 → HasGoodStep p q w phi a)
    (hdenom : (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1, ReachesOneIn n k ∧
      ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) * Real.log (n : ℝ) ≤ (k : ℝ) := by
  intro N
  obtain ⟨n, hnN, k, hk1, hreach, hratio⟩ :=
    infinitely_many_high_ones_ratio_of_potential
      hw ha05 ha03 hreach0 hones0 hk0 hmaxPhi hanchor hstep N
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

/-- Convenience corollary for an explicit real constant `c ≤ q / (q log 2 - p log 3)`. -/
theorem infinitely_many_explicit_const_of_potential {p q w a0 k0 e0 : ℕ} {maxPhi : Int}
    {phi : Array Int} {c : ℝ}
    (hw : 1 ≤ w)
    (ha05 : 5 ≤ a0) (ha03 : a0 % 3 ≠ 0)
    (hreach0 : ReachesOneIn a0 k0) (hones0 : onesCount a0 k0 = e0)
    (hk0 : 1 ≤ k0)
    (hmaxPhi : ∀ r, r < 3 ^ w → r % 3 ≠ 0 → phiVal phi r ≤ maxPhi)
    (hanchor : (p : ℤ) * (k0 : ℤ) + maxPhi ≤ (q : ℤ) * (e0 : ℤ) + phiVal phi (a0 % 3 ^ w))
    (hstep : ∀ a, 5 ≤ a → a % 3 ≠ 0 → HasGoodStep p q w phi a)
    (hdenom : (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2)
    (hc : c ≤ (q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1, ReachesOneIn n k ∧ c * Real.log (n : ℝ) ≤ (k : ℝ) := by
  intro N
  obtain ⟨n, hnN, k, hk1, hreach, hbound⟩ :=
    infinitely_many_long_stopping_time_of_potential
      hw ha05 ha03 hreach0 hones0 hk0 hmaxPhi hanchor hstep hdenom N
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
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn1)
  have hc_mul : c * Real.log (n : ℝ) ≤
      ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right hc hlog_nonneg
  exact ⟨n, hnN, k, hk1, hreach, le_trans hc_mul hbound⟩

end CollatzStoppingTime
