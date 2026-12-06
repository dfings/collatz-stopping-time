/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzStoppingTime.PotentialCert

/-!
# Collatz Stopping Time: Proven-Sound Dynamic-Programming & Pruned-DFS Verifier

Formalizes and verifies the full fast verifier used for Applegate–Lagarias (`14/29`),
Amano (`1/2`), and record-scale coarse-landing potential certificates (`15/29`):
- `pow3Array`: precomputed powers of `3`.
- `buildDPExact` + `buildDPExact_sound`: exact DP score tables `dp[1..tabD]`.
- `buildUbOdd`: search-only upper-bound pruning tables (soundness never relies on pruning).
- `dfsEvenLoop`, `dfsExact`, `findLeafRoot`, `findLeafExact`, `exploreSubtree`, `verifyCoarseAll`:
  complete decidable verifier with formal soundness theorem `infinitely_many_of_verifyCoarseAll`.
-/

set_option linter.style.longLine false

namespace CollatzStoppingTime

private lemma getD_eq_getElem {α : Type*} (a : Array α) {i : ℕ} (hi : i < a.size) (d : α) :
    a.getD i d = a[i] := by
  rw [Array.getD]
  split_ifs
  rfl

private lemma getD_setBang {α : Type*} (a : Array α) (i j : ℕ) (v d : α) :
    (a.set! i v).getD j d = if i = j ∧ j < a.size then v else a.getD j d := by
  by_cases hj : j < a.size
  · have hlt : j < (a.set! i v).size := by
      rw [Array.set!, Array.size_setIfInBounds]
      exact hj
    have hget : (a.setIfInBounds i v)[j] = if i = j then v else a[j] :=
      Array.getElem_setIfInBounds hj
    have h1 : (a.set! i v).getD j d = (a.setIfInBounds i v)[j] :=
      getD_eq_getElem (a.set! i v) hlt d
    have h2 : a.getD j d = a[j] := getD_eq_getElem a hj d
    rw [h1, hget, h2]
    simp [hj]
  · simp [Array.getD, Array.set!, hj]

/-- Soundness invariant for a DP or DFS score `v` at `(d, r)`:
every coprime `a ≥ 5` with `a % 3^d = r` admits a backward path achieving score `≥ v`. -/
def ValidScore (p q w : ℕ) (phi : Array Int) (coarse : Array (Array Int))
    (d r : ℕ) (v : Int) (nonempty : Bool) : Prop :=
  ∀ a : ℕ, 5 ≤ a → a % 3 ≠ 0 → a % 3 ^ d = r →
    ∃ path : List Step, (nonempty = true → 1 ≤ path.length) ∧
      ∃ r_end d_end, simPathEnd r d path = some (r_end, d_end) ∧
        v ≤ (q : ℤ) * (oddCount path : ℤ) - (p : ℤ) * (path.length : ℤ) +
          phiAt w phi coarse d_end r_end

lemma validScore_mono {p q w d r : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {v1 v2 : Int} {b1 b2 : Bool}
    (hv : v1 ≤ v2) (hb : b1 = true → b2 = true)
    (h : ValidScore p q w phi coarse d r v2 b2) :
    ValidScore p q w phi coarse d r v1 b1 := by
  intro a ha5 ha3 hmod
  obtain ⟨path, hlen, r_end, d_end, hsim, hsc⟩ := h a ha5 ha3 hmod
  exact ⟨path, fun h1 => hlen (hb h1), r_end, d_end, hsim, le_trans hv hsc⟩

lemma validScore_zero {p q w d r : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    (hdw : d ≤ w) :
    ValidScore p q w phi coarse d r (phiVal (coarse.getD d #[]) r) false := by
  intro _ _ _ _
  refine ⟨[], fun h => absurd h (by decide), r, d, rfl, ?_⟩
  simp [phiAt, hdw, oddCount]

lemma validScore_even {p q w d r : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {v : Int} {b : Bool} (hd : 1 ≤ d)
    (h : ValidScore p q w phi coarse d ((2 * r) % 3 ^ d) v b) :
    ValidScore p q w phi coarse d r (v - (p : ℤ)) true := by
  intro a ha5 ha3 hmod
  obtain ⟨hb5, hb3, _, _, hbmod⟩ := step_even_ok ha5 ha3 hd hmod
  obtain ⟨path, _, r_end, d_end, hsim, hsc⟩ :=
    h (applyStep .even a) hb5 hb3 hbmod
  refine ⟨.even :: path, fun _ => by simp, r_end, d_end, ?_, ?_⟩
  · have hd0 : d ≠ 0 := by omega
    simpa [simPathEnd, hd0] using hsim
  · simp only [oddCount, List.length_cons]
    have hcast : ((path.length + 1 : ℕ) : ℤ) = (path.length : ℤ) + 1 := by omega
    rw [hcast]
    linarith

lemma validScore_odd {p q w d r : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {v : Int} {b : Bool} (hd : 2 ≤ d) (hr3 : r % 3 = 2)
    (hr'3 : (((2 * r - 1) / 3) % 3 ^ (d - 1)) % 3 ≠ 0)
    (h : ValidScore p q w phi coarse (d - 1) (((2 * r - 1) / 3) % 3 ^ (d - 1)) v b) :
    ValidScore p q w phi coarse d r (v + (q : ℤ) - (p : ℤ)) true := by
  intro a ha5 _ hmod
  obtain ⟨hb5, hb3, _, _, hbmod⟩ := step_odd_ok ha5 hd hmod hr3 hr'3
  obtain ⟨path, _, r_end, d_end, hsim, hsc⟩ :=
    h (applyStep .odd a) hb5 hb3 hbmod
  refine ⟨.odd :: path, fun _ => by simp, r_end, d_end, ?_, ?_⟩
  · have hd2 : ¬ (d < 2) := by omega
    have hr3' : ¬ (r % 3 ≠ 2) := by omega
    simpa [simPathEnd, hd2, hr3', hr'3] using hsim
  · simp only [oddCount, List.length_cons]
    have hcast_e : ((oddCount path + 1 : ℕ) : ℤ) = (oddCount path : ℤ) + 1 := by omega
    have hcast_k : ((path.length + 1 : ℕ) : ℤ) = (path.length : ℤ) + 1 := by omega
    rw [hcast_e, hcast_k]
    linarith

lemma validScore_to_hasGoodStep {p q w d r : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    (hvalid : ValidCoarseTable w phi coarse) (hw : 1 ≤ w) (hwd : w ≤ d)
    (hvs : ValidScore p q w phi coarse d r (phiVal phi (r % 3 ^ w)) true) :
    ∀ a : ℕ, 5 ≤ a → a % 3 ≠ 0 → a % 3 ^ d = r → HasGoodStep p q w phi a := by
  intro a ha5 ha3 hmod
  obtain ⟨path, hlen, r_end, d_end, hsim, hsc⟩ := hvs a ha5 ha3 hmod
  have hs1 : 1 ≤ path.length := hlen rfl
  obtain ⟨ha'5, ha'3, hd_end, hmod_end, hTs, h5s, hones⟩ :=
    simPathEnd_sound hsim ha5 ha3 (by omega) hmod
  set a' := applyPath path a
  have hphi_end : phiAt w phi coarse d_end r_end ≤ phiVal phi (a' % 3 ^ w) := by
    rw [← hmod_end]
    exact phiAt_le_phi hvalid hd_end ha'3
  have hdvd : 3 ^ w ∣ 3 ^ d := Nat.pow_dvd_pow 3 hwd
  have hr_mod : r % 3 ^ w = a % 3 ^ w := by
    rw [← hmod]
    exact Nat.mod_mod_of_dvd a hdvd
  refine ⟨a', path.length, ha'5, ha'3, hs1, hTs, h5s, ?_⟩
  rw [hones, ← hr_mod]
  linarith

lemma pow3Array_spec (maxD : ℕ) :
    (pow3Array maxD).size = maxD + 1 ∧ ∀ i, i ≤ maxD → (pow3Array maxD).getD i 0 = 3 ^ i := by
  induction maxD with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ n ih =>
    obtain ⟨hsize, hget⟩ := ih
    have hpush_size : ((pow3Array n).push ((pow3Array n).getD n 1 * 3)).size = n + 2 := by
      rw [Array.size_push, hsize]
    refine ⟨hpush_size, ?_⟩
    intro i hi
    change ((pow3Array n).push ((pow3Array n).getD n 1 * 3)).getD i 0 = 3 ^ i
    have hlt_push : i < ((pow3Array n).push ((pow3Array n).getD n 1 * 3)).size := by
      omega
    have hpush_get :
        ((pow3Array n).push ((pow3Array n).getD n 1 * 3)).getD i 0 =
          ((pow3Array n).push ((pow3Array n).getD n 1 * 3))[i] :=
      getD_eq_getElem _ hlt_push 0
    rw [hpush_get, Array.getElem_push]
    split_ifs with hlt
    · have hin : i ≤ n := by omega
      have h0 := hget i hin
      have h0' : (pow3Array n).getD i 0 = (pow3Array n)[i] := getD_eq_getElem _ hlt 0
      rw [← h0', h0]
    · have hin : i = n + 1 := by omega
      subst hin
      have hnlt : n < (pow3Array n).size := by omega
      have hprev := hget n (le_refl n)
      have hprev1 : (pow3Array n).getD n 1 = (pow3Array n).getD n 0 := by
        rw [getD_eq_getElem _ hnlt 1, getD_eq_getElem _ hnlt 0]
      rw [hprev1, hprev, pow_succ]

lemma pow3Array_getD {maxD i : ℕ} (hi : i ≤ maxD) :
    (pow3Array maxD).getD i 0 = 3 ^ i :=
  (pow3Array_spec maxD).2 i hi

lemma pow3Array_getD_one {maxD i : ℕ} (hi : i ≤ maxD) :
    (pow3Array maxD).getD i 1 = 3 ^ i := by
  have hlt : i < (pow3Array maxD).size := by
    rw [(pow3Array_spec maxD).1]
    omega
  have h := pow3Array_getD hi
  simpa [Array.getD, hlt] using h

/-- Soundness invariant for a DP layer array at depth `d`. -/
def LayerSound (p q w : ℕ) (phi : Array Int) (coarse : Array (Array Int))
    (d : ℕ) (layer : Array Int) (nonempty : Bool) : Prop :=
  ∀ r, r < 3 ^ d → r % 3 ≠ 0 → NEG_INF < layer.getD r NEG_INF →
    ValidScore p q w phi coarse d r (layer.getD r NEG_INF) nonempty

private lemma layerSound_setBang {p q w d r : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {layer : Array Int} {cand : Int} {bCur : Bool}
    (hlayer : LayerSound p q w phi coarse d layer bCur)
    (hval : ValidScore p q w phi coarse d r cand bCur) :
    LayerSound p q w phi coarse d (layer.set! r cand) bCur := by
  intro r0 hr0 hr03 hgt
  rw [getD_setBang] at hgt ⊢
  by_cases hcond : r = r0 ∧ r0 < layer.size
  · simp only [hcond]
    obtain ⟨heq, _⟩ := hcond
    subst heq
    exact hval
  · simp only [hcond, ↓reduceIte] at hgt ⊢
    exact hlayer r0 hr0 hr03 hgt

private lemma div3_sub_eq_mod {r mPrev : ℕ} (hr : r < 3 * mPrev) :
    (if (2 * r - 1) / 3 ≥ mPrev then (2 * r - 1) / 3 - mPrev else (2 * r - 1) / 3) =
      ((2 * r - 1) / 3) % mPrev := by
  have hlt : (2 * r - 1) / 3 < 2 * mPrev := by omega
  by_cases hge : mPrev ≤ (2 * r - 1) / 3
  · simp only [hge, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  · have hnot : ¬ (2 * r - 1) / 3 ≥ mPrev := by omega
    simp only [hnot, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by omega)).symm

lemma relaxOddStep_sound {p q w d r : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {prev layer : Array Int} {bPrev bCur : Bool}
    (hd : 2 ≤ d) (hr : r < 3 ^ d)
    (hprev : LayerSound p q w phi coarse (d - 1) prev bPrev)
    (hlayer : LayerSound p q w phi coarse d layer bCur) :
    LayerSound p q w phi coarse d (relaxOddStep p q (3 ^ (d - 1)) prev layer r) bCur := by
  unfold relaxOddStep
  by_cases hr3 : r % 3 = 2
  · simp only [hr3, ↓reduceIte]
    set mPrev := 3 ^ (d - 1)
    have hpow : 3 ^ d = 3 * mPrev := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hnr_eq : (if (2 * r - 1) / 3 ≥ mPrev then (2 * r - 1) / 3 - mPrev else (2 * r - 1) / 3) =
        ((2 * r - 1) / 3) % mPrev :=
      div3_sub_eq_mod (by omega)
    rw [hnr_eq]
    split_ifs with hnr3 hpv hcand
    · have hm_pos : 0 < mPrev := pow_pos (by decide) (d - 1)
      have hnr_lt : ((2 * r - 1) / 3) % mPrev < mPrev := Nat.mod_lt _ hm_pos
      have hprev_nr : ValidScore p q w phi coarse (d - 1) (((2 * r - 1) / 3) % mPrev)
          (prev.getD (((2 * r - 1) / 3) % mPrev) NEG_INF) bPrev :=
        hprev _ hnr_lt hnr3 hpv
      have hodd : ValidScore p q w phi coarse d r
          (prev.getD (((2 * r - 1) / 3) % mPrev) NEG_INF + (q : ℤ) - (p : ℤ)) bCur :=
        validScore_mono (le_refl _) (fun _ => rfl) (validScore_odd hd hr3 hnr3 hprev_nr)
      exact layerSound_setBang hlayer hodd
    · exact hlayer
    · exact hlayer
    · exact hlayer
  · simp only [hr3, ↓reduceIte]
    exact hlayer

lemma relaxOddLoop_sound {p q w d k : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {prev acc : Array Int} {bPrev bCur : Bool}
    (hd : 2 ≤ d) (hk : k ≤ 3 ^ (d - 1))
    (hprev : LayerSound p q w phi coarse (d - 1) prev bPrev)
    (hacc : LayerSound p q w phi coarse d acc bCur) :
    LayerSound p q w phi coarse d (relaxOddLoop p q (3 ^ (d - 1)) prev acc k) bCur := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ k ih =>
    have hpow : 3 ^ d = 3 * 3 ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hr : 3 * k + 2 < 3 ^ d := by omega
    have hstep := relaxOddStep_sound hd hr hprev hacc
    exact ih (by omega) hstep

lemma relaxEvenStep_sound {p q w d c : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {layer : Array Int} {bCur : Bool}
    (hd : 1 ≤ d) (_hc : c < 3 ^ d) (hc3 : c % 3 ≠ 0)
    (hlayer : LayerSound p q w phi coarse d layer bCur) :
    LayerSound p q w phi coarse d (relaxEvenStep p layer c ((2 * c) % 3 ^ d)) bCur := by
  unfold relaxEvenStep
  set nxt := (2 * c) % 3 ^ d
  dsimp only []
  by_cases hnv : NEG_INF < layer.getD nxt NEG_INF
  · simp only [hnv, ↓reduceIte]
    by_cases hcand : layer.getD c NEG_INF < layer.getD nxt NEG_INF - (p : ℤ)
    · simp only [hcand, ↓reduceIte]
      have hnxt_lt : nxt < 3 ^ d := Nat.mod_lt _ (pow_pos (by decide) d)
      have h3dvd : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
      have hnxt_mod3 : nxt % 3 = (2 * c) % 3 := Nat.mod_mod_of_dvd (2 * c) h3dvd
      have hnxt3 : nxt % 3 ≠ 0 := by omega
      have hprev_nxt : ValidScore p q w phi coarse d nxt (layer.getD nxt NEG_INF) bCur :=
        hlayer nxt hnxt_lt hnxt3 hnv
      have heven : ValidScore p q w phi coarse d c (layer.getD nxt NEG_INF - (p : ℤ)) bCur :=
        validScore_mono (le_refl _) (fun _ => rfl) (validScore_even hd hprev_nxt)
      exact layerSound_setBang hlayer heven
    · simp only [hcand, ↓reduceIte]
      exact hlayer
  · simp only [hnv, ↓reduceIte]
    exact hlayer

lemma relaxEvenCycleLoop_sound {p q w d rem c : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {acc : Array Int} {bCur : Bool}
    (hd : 1 ≤ d) (hacc : LayerSound p q w phi coarse d acc bCur) :
    LayerSound p q w phi coarse d (relaxEvenCycleLoop p (3 ^ d) acc c rem) bCur := by
  induction rem generalizing acc c with
  | zero => exact hacc
  | succ rem ih =>
    dsimp only [relaxEvenCycleLoop]
    by_cases hcond : c < 3 ^ d ∧ c % 3 ≠ 0
    · simp only [eq_true hcond, ↓reduceIte]
      exact ih (relaxEvenStep_sound hd hcond.1 hcond.2 hacc)
    · simp only [eq_false hcond, ↓reduceIte]
      exact ih hacc

private lemma initCoarseLayerLoop_sound {p q w d r m fuel : ℕ}
    {phi : Array Int} {coarse : Array (Array Int)} {acc : Array Int}
    (hdw : d ≤ w) (hacc : LayerSound p q w phi coarse d acc false) :
    LayerSound p q w phi coarse d (initCoarseLayerLoop (coarse.getD d #[]) acc r m fuel) false := by
  induction fuel generalizing acc r with
  | zero => exact hacc
  | succ fuel ih =>
    dsimp only [initCoarseLayerLoop]
    split_ifs with hrm hcop
    · exact ih (layerSound_setBang hacc (validScore_zero hdw))
    · exact ih hacc
    · exact hacc

private lemma negInf_layerSound {p q w d m : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {b : Bool} :
    LayerSound p q w phi coarse d (Array.replicate m NEG_INF) b := by
  intro r _ _ hgt
  have hget : (Array.replicate m NEG_INF).getD r NEG_INF = NEG_INF := by
    simp [Array.getD, Array.getElem_replicate]
  rw [hget] at hgt
  omega

lemma buildDPExactAux_spec {p q w tabD maxD : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {pow3 : Array Nat} (hpow3 : pow3 = pow3Array maxD) (htm : tabD ≤ maxD) :
    (buildDPExactAux p q w phi coarse pow3 tabD).size = tabD + 1 ∧
    ∀ d, 1 ≤ d → d ≤ tabD →
      LayerSound p q w phi coarse d
        ((buildDPExactAux p q w phi coarse pow3 tabD).getD d #[]) (decide (w + 1 ≤ d)) := by
  subst hpow3
  suffices h : ∀ k, k ≤ tabD →
      (buildDPExactAux p q w phi coarse (pow3Array maxD) k).size = k + 1 ∧
      ∀ d, 1 ≤ d → d ≤ k →
        LayerSound p q w phi coarse d
          ((buildDPExactAux p q w phi coarse (pow3Array maxD) k).getD d #[]) (decide (w + 1 ≤ d)) from
    h tabD (le_refl tabD)
  intro k hk
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro d hd1 hd0
    omega
  | succ k ih =>
    obtain ⟨hsize, hprev_all⟩ := ih (by omega)
    dsimp only [buildDPExactAux]
    have hm_eq : (pow3Array maxD).getD (k + 1) 1 = 3 ^ (k + 1) := pow3Array_getD_one (by omega)
    have hmPrev_eq : (pow3Array maxD).getD k 1 = 3 ^ k := pow3Array_getD_one (by omega)
    set prevAll := buildDPExactAux p q w phi coarse (pow3Array maxD) k
    set prevLayer := prevAll.getD k #[]
    set bCur := decide (w + 1 ≤ k + 1)
    set initLayer :=
      if k + 1 ≤ w then
        initCoarseLayerLoop (coarse.getD (k + 1) #[])
          (Array.replicate ((pow3Array maxD).getD (k + 1) 1) NEG_INF) 0
          ((pow3Array maxD).getD (k + 1) 1) ((pow3Array maxD).getD (k + 1) 1)
      else Array.replicate ((pow3Array maxD).getD (k + 1) 1) NEG_INF
    have hinit : LayerSound p q w phi coarse (k + 1) initLayer bCur := by
      dsimp only [initLayer]
      by_cases hkw : k + 1 ≤ w
      · have hbFalse : bCur = false := by simp [bCur]; omega
        simp only [hkw, ↓reduceIte, hbFalse]
        exact initCoarseLayerLoop_sound hkw negInf_layerSound
      · simp only [hkw, ↓reduceIte]
        exact negInf_layerSound
    set afterOdd :=
      if 1 ≤ k then
        relaxOddLoop p q ((pow3Array maxD).getD k 1) prevLayer initLayer
          ((pow3Array maxD).getD k 1)
      else initLayer
    have hafterOdd : LayerSound p q w phi coarse (k + 1) afterOdd bCur := by
      dsimp only [afterOdd]
      by_cases hk1 : 1 ≤ k
      · simp only [hk1, ↓reduceIte]
        have hk_eq : (k + 1) - 1 = k := by omega
        have hprev_sound :
            LayerSound p q w phi coarse ((k + 1) - 1) prevLayer (decide (w + 1 ≤ k)) := by
          rw [hk_eq]
          exact hprev_all k hk1 (le_refl k)
        rw [hmPrev_eq]
        exact relaxOddLoop_sound (k := 3 ^ k) (by omega : 2 ≤ k + 1)
          (by rw [hk_eq]) hprev_sound hinit
      · simp only [hk1, ↓reduceIte]
        exact hinit
    set m := (pow3Array maxD).getD (k + 1) 1
    set cycLen := 2 * m / 3
    set cInit := (1 + m) / 2
    set pass1 := relaxEvenCycleLoop p m afterOdd cInit cycLen
    set pass2 := relaxEvenCycleLoop p m pass1 cInit cycLen
    have hpass1 : LayerSound p q w phi coarse (k + 1) pass1 bCur := by
      have hp1 := relaxEvenCycleLoop_sound (rem := cycLen) (c := cInit)
        (by omega : 1 ≤ k + 1) hafterOdd
      dsimp only [pass1]
      rwa [hm_eq]
    have hpass2 : LayerSound p q w phi coarse (k + 1) pass2 bCur := by
      have hp2 := relaxEvenCycleLoop_sound (rem := cycLen) (c := cInit)
        (by omega : 1 ≤ k + 1) hpass1
      dsimp only [pass2]
      rwa [hm_eq]
    have hpush_size : (prevAll.push pass2).size = k + 2 := by
      rw [Array.size_push, hsize]
    refine ⟨hpush_size, ?_⟩
    intro d hd1 hdk
    have hlt_push : d < (prevAll.push pass2).size := by
      rw [hpush_size]
      omega
    have hget_push : (prevAll.push pass2).getD d #[] = (prevAll.push pass2)[d] :=
      getD_eq_getElem _ hlt_push #[]
    rw [hget_push, Array.getElem_push]
    split_ifs with hdlt
    · have hdk' : d ≤ k := by omega
      have hsub := hprev_all d hd1 hdk'
      have hget_prev : prevAll.getD d #[] = prevAll[d] := getD_eq_getElem _ hdlt #[]
      rwa [← hget_prev]
    · have hd_eq : d = k + 1 := by omega
      subst hd_eq
      exact hpass2

lemma dfsEvenLoop_sound {p q w curD : ℕ} {phi : Array Int} {coarse : Array (Array Int)}
    {phiIn budget : Int} {maxKCap k e m rM fuel : ℕ} {stepFn : ℕ → ℕ → ℕ → Bool}
    (hd : 2 ≤ curD) (hr : rM < 3 ^ curD)
    (hstep : ∀ nr nk ne, nr < 3 ^ (curD - 1) → nr % 3 ≠ 0 → stepFn nr nk ne = true →
      ValidScore p q w phi coarse (curD - 1) nr
        (phiIn + (p : ℤ) * (nk : ℤ) - (q : ℤ) * (ne : ℤ)) false)
    (hrun : dfsEvenLoop p phiIn budget maxKCap (3 ^ curD) (3 ^ (curD - 1))
      stepFn k e m rM fuel = true) :
    ValidScore p q w phi coarse curD rM
      (phiIn + (p : ℤ) * ((k + m : ℕ) : ℤ) - (q : ℤ) * (e : ℤ)) true := by
  induction fuel generalizing m rM with
  | zero => simp [dfsEvenLoop] at hrun
  | succ fuel ih =>
    dsimp only [dfsEvenLoop] at hrun
    by_cases hbud : (p : ℤ) * ((k + m : ℕ) : ℤ) ≤ budget && k + m + 1 ≤ maxKCap
    · simp only [hbud, ↓reduceIte] at hrun
      set hit :=
        if rM % 3 = 2 then
          let nr0 := (2 * rM - 1) / 3
          let nr := if nr0 ≥ 3 ^ (curD - 1) then nr0 - 3 ^ (curD - 1) else nr0
          if nr % 3 ≠ 0 then stepFn nr (k + m + 1) (e + 1) else false
        else false
      by_cases hhit : hit = true
      · clear hrun
        have hpow : 3 ^ curD = 3 * 3 ^ (curD - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        dsimp only [hit] at hhit
        by_cases hr3 : rM % 3 = 2
        · simp only [hr3, ↓reduceIte] at hhit
          have hnr_eq : (if (2 * rM - 1) / 3 ≥ 3 ^ (curD - 1) then
              (2 * rM - 1) / 3 - 3 ^ (curD - 1) else (2 * rM - 1) / 3) =
              ((2 * rM - 1) / 3) % 3 ^ (curD - 1) :=
            div3_sub_eq_mod (by omega)
          rw [hnr_eq] at hhit
          by_cases hnr3 : (((2 * rM - 1) / 3) % 3 ^ (curD - 1)) % 3 ≠ 0
          · simp only [eq_true hnr3, ↓reduceIte] at hhit
            set nr := ((2 * rM - 1) / 3) % 3 ^ (curD - 1)
            have hnr_lt : nr < 3 ^ (curD - 1) := Nat.mod_lt _ (pow_pos (by decide) (curD - 1))
            have hsub := hstep nr (k + m + 1) (e + 1) hnr_lt hnr3 hhit
            have hodd := validScore_odd hd hr3 hnr3 hsub
            have hcast_k : ((k + m + 1 : ℕ) : ℤ) = ((k + m : ℕ) : ℤ) + 1 := by omega
            have hcast_e : ((e + 1 : ℕ) : ℤ) = (e : ℤ) + 1 := by omega
            refine validScore_mono (le_of_eq ?_) (fun h => h) hodd
            rw [hcast_k, hcast_e]
            ring
          · simp only [eq_false hnr3, ↓reduceIte] at hhit
            cases hhit
        · simp only [hr3, ↓reduceIte] at hhit
          cases hhit
      · simp only [hhit] at hrun
        set rNext := if rM + rM ≥ 3 ^ curD then rM + rM - 3 ^ curD else rM + rM
        have h2r_lt : rM + rM < 2 * 3 ^ curD := by omega
        have hnext_eq : rNext = (2 * rM) % 3 ^ curD := by
          dsimp only [rNext]
          by_cases hge : 3 ^ curD ≤ rM + rM
          · simp only [hge, ↓reduceIte]
            rw [show 2 * rM = rM + rM by ring, Nat.mod_eq_sub_mod hge,
              Nat.mod_eq_of_lt (by omega)]
          · have hnot : ¬ rM + rM ≥ 3 ^ curD := by omega
            simp only [hnot, ↓reduceIte]
            rw [show 2 * rM = rM + rM by ring, Nat.mod_eq_of_lt (by omega)]
        have hnext_lt : rNext < 3 ^ curD := by
          rw [hnext_eq]
          exact Nat.mod_lt _ (pow_pos (by decide) curD)
        have hih := ih hnext_lt hrun
        rw [hnext_eq] at hih
        have heven := validScore_even (by omega : 1 ≤ curD) hih
        have hcast_k : ((k + (m + 1) : ℕ) : ℤ) = ((k + m : ℕ) : ℤ) + 1 := by omega
        refine validScore_mono (le_of_eq ?_) (fun h => h) heven
        rw [hcast_k]
        ring
    · simp only [hbud] at hrun
      cases hrun

theorem dfsExact_sound {p q w tabD ubJ0 ubMaxJ maxKCap maxD curD curR k e : ℕ}
    {phi : Array Int} {coarse dp ubOdd : Array (Array Int)}
    {phiIn maxTailBonus : Int} {pow3 : Array Nat}
    (hpow3 : pow3 = pow3Array maxD)
    (hwt : w + 1 ≤ tabD) (hw : 1 ≤ w)
    (htd : tabD ≤ curD) (hcd : curD ≤ maxD) (hcr : curR < 3 ^ curD) (hcr3 : curR % 3 ≠ 0)
    (hdp : ∀ d, 1 ≤ d → d ≤ tabD →
      LayerSound p q w phi coarse d (dp.getD d #[]) (decide (w + 1 ≤ d)))
    (hrun : dfsExact p q w tabD ubJ0 ubMaxJ maxKCap phiIn maxTailBonus dp ubOdd pow3
      curD curR k e = true) :
    ValidScore p q w phi coarse curD curR
      (phiIn + (p : ℤ) * (k : ℤ) - (q : ℤ) * (e : ℤ)) false := by
  subst hpow3
  induction curD generalizing curR k e with
  | zero => omega
  | succ prevD ih =>
    unfold dfsExact at hrun
    by_cases hle : prevD + 1 ≤ tabD
    · simp only [hle, ↓reduceIte] at hrun
      have hcur_eq : prevD + 1 = tabD := by omega
      simp only [hcur_eq, Bool.and_eq_true, decide_eq_true_eq] at hrun
      obtain ⟨hgt, hsc⟩ := hrun
      have hlayer := hdp tabD (by omega) (le_refl tabD)
      have hvs := hlayer curR (by rwa [← hcur_eq]) hcr3 hgt
      rw [hcur_eq]
      exact validScore_mono (by linarith) (fun h => by cases h) hvs
    · simp only [hle, ↓reduceIte] at hrun
      by_cases hub : (q : ℤ) * (e : ℤ) - (p : ℤ) * (k : ℤ) +
          ubAboveTab p q w ubJ0 ubMaxJ maxTailBonus ubOdd (pow3Array maxD) curR (prevD + 1 - w) < phiIn
      · simp only [hub, ↓reduceIte] at hrun
        cases hrun
      · simp only [hub, ↓reduceIte] at hrun
        have hpow_cur : (pow3Array maxD).getD (prevD + 1) 1 = 3 ^ (prevD + 1) :=
          pow3Array_getD_one hcd
        have hpow_prev : (pow3Array maxD).getD prevD 1 = 3 ^ prevD :=
          pow3Array_getD_one (by omega)
        rw [show (prevD + 1 - 1) = prevD by omega, hpow_cur, hpow_prev] at hrun
        by_cases heq : prevD + 1 = tabD + 1
        · simp only [heq, ↓reduceIte] at hrun
          have heq_prev : prevD = tabD := by omega
          rw [← heq] at hrun
          have hstep : ∀ (nr nk ne : ℕ), nr < 3 ^ prevD → nr % 3 ≠ 0 →
              (fun (nr nk ne : ℕ) =>
                let nextBest := (dp.getD tabD #[]).getD nr NEG_INF
                decide (NEG_INF < nextBest) &&
                  decide (phiIn ≤ (q : ℤ) * (ne : ℤ) - (p : ℤ) * (nk : ℤ) + nextBest)) nr nk ne = true →
              ValidScore p q w phi coarse prevD nr
                (phiIn + (p : ℤ) * (nk : ℤ) - (q : ℤ) * (ne : ℤ)) false := by
            intro nr nk ne hnr hnr3 hbool
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbool
            obtain ⟨hgt, hsc⟩ := hbool
            have hlayer := hdp prevD (by omega) (by omega)
            rw [← heq_prev] at hgt hsc
            have hvs := hlayer nr hnr hnr3 hgt
            exact validScore_mono (by linarith) (fun h => by cases h) hvs
          have hloop := dfsEvenLoop_sound (by omega : 2 ≤ prevD + 1) hcr hstep hrun
          exact validScore_mono (by simp) (fun h => by cases h) hloop
        · simp only [heq, ↓reduceIte] at hrun
          have hprev_ge : tabD ≤ prevD := by omega
          have hstep : ∀ (nr nk ne : ℕ), nr < 3 ^ prevD → nr % 3 ≠ 0 →
              dfsExact p q w tabD ubJ0 ubMaxJ maxKCap phiIn maxTailBonus dp ubOdd
                (pow3Array maxD) prevD nr nk ne = true →
              ValidScore p q w phi coarse prevD nr
                (phiIn + (p : ℤ) * (nk : ℤ) - (q : ℤ) * (ne : ℤ)) false :=
            fun nr nk ne hnr hnr3 hrec => ih hprev_ge (by omega) hnr hnr3 hrec
          have hloop := dfsEvenLoop_sound (by omega : 2 ≤ prevD + 1) hcr hstep hrun
          exact validScore_mono (by simp) (fun h => by cases h) hloop

/-- Root leaf check at `d = w`: tests 1 `.odd` step into `dp[w-1]` (if `w ≥ 2`) or 1 `.even` step into `dp[w]`. -/
theorem findLeafRoot_sound {p q w tabD maxD r : ℕ} {phi : Array Int}
    {coarse dp : Array (Array Int)} {pow3 : Array Nat}
    (hpow3 : pow3 = pow3Array maxD) (hw : 1 ≤ w) (hwm : w ≤ maxD)
    (hr : r < 3 ^ w) (hr3 : r % 3 ≠ 0)
    (hdp : ∀ d, 1 ≤ d → d ≤ tabD →
      LayerSound p q w phi coarse d (dp.getD d #[]) (decide (w + 1 ≤ d)))
    (hwt : w ≤ tabD)
    (hrun : findLeafRoot p q w phi dp pow3 r = true) :
    ValidScore p q w phi coarse w r (phiVal phi (r % 3 ^ w)) true := by
  subst hpow3
  unfold findLeafRoot at hrun
  rw [pow3Array_getD_one hwm] at hrun
  dsimp only [] at hrun
  have hr_eq : r % 3 ^ w = r := Nat.mod_eq_of_lt hr
  rw [hr_eq]
  set oddOk :=
    if 2 ≤ w && r % 3 = 2 then
      let mPrev := (pow3Array maxD).getD (w - 1) 1
      let nr0 := (2 * r - 1) / 3
      let nr := if nr0 ≥ mPrev then nr0 - mPrev else nr0
      if nr % 3 ≠ 0 then
        let best := (dp.getD (w - 1) #[]).getD nr NEG_INF
        decide (NEG_INF < best) && decide (phiVal phi r ≤ ((q : ℤ) - (p : ℤ)) + best)
      else false
    else false
  change (if oddOk = true then true else
      let evenR := if r + r ≥ 3 ^ w then r + r - 3 ^ w else r + r
      let best := (dp.getD w #[]).getD evenR NEG_INF
      decide (NEG_INF < best) && decide (phiVal phi r ≤ -(p : ℤ) + best)) = true at hrun
  by_cases hodd : oddOk = true
  · clear hrun
    dsimp only [oddOk] at hodd
    by_cases hcond : (2 ≤ w && r % 3 = 2) = true
    · simp only [hcond, ↓reduceIte] at hodd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hw2, hr3_2⟩ := hcond
      have hmPrev_eq : (pow3Array maxD).getD (w - 1) 1 = 3 ^ (w - 1) :=
        pow3Array_getD_one (by omega)
      have hpow : 3 ^ w = 3 * 3 ^ (w - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hw]
      have hnr_eq : (if (2 * r - 1) / 3 ≥ 3 ^ (w - 1) then
          (2 * r - 1) / 3 - 3 ^ (w - 1) else (2 * r - 1) / 3) =
          ((2 * r - 1) / 3) % 3 ^ (w - 1) :=
        div3_sub_eq_mod (by omega)
      rw [hmPrev_eq, hnr_eq] at hodd
      by_cases hnr3 : (((2 * r - 1) / 3) % 3 ^ (w - 1)) % 3 ≠ 0
      · simp only [eq_true hnr3, ↓reduceIte] at hodd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hodd
        set nr := ((2 * r - 1) / 3) % 3 ^ (w - 1)
        have hnr_lt : nr < 3 ^ (w - 1) := Nat.mod_lt _ (pow_pos (by decide) (w - 1))
        have hlayer := hdp (w - 1) (by omega) (by omega)
        have hvs := hlayer nr hnr_lt hnr3 hodd.1
        exact validScore_mono (by linarith) (fun h => h) (validScore_odd hw2 hr3_2 hnr3 hvs)
      · simp only [eq_false hnr3, ↓reduceIte] at hodd
        cases hodd
    · simp only [hcond] at hodd
      cases hodd
  · simp only [eq_false hodd, ↓reduceIte] at hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrun
    obtain ⟨hgt, hsc⟩ := hrun
    set evenR := if r + r ≥ 3 ^ w then r + r - 3 ^ w else r + r
    have h2r_lt : r + r < 2 * 3 ^ w := by omega
    have heven_eq : evenR = (2 * r) % 3 ^ w := by
      dsimp only [evenR]
      by_cases hge : 3 ^ w ≤ r + r
      · simp only [hge, ↓reduceIte]
        rw [show 2 * r = r + r by ring, Nat.mod_eq_sub_mod hge,
          Nat.mod_eq_of_lt (by omega)]
      · have hnot : ¬ r + r ≥ 3 ^ w := by omega
        simp only [hnot, ↓reduceIte]
        rw [show 2 * r = r + r by ring, Nat.mod_eq_of_lt (by omega)]
    have heven_lt : evenR < 3 ^ w := by
      rw [heven_eq]
      exact Nat.mod_lt _ (pow_pos (by decide) w)
    have h3dvd : 3 ∣ 3 ^ w := dvd_pow_self 3 (by omega)
    have heven3 : evenR % 3 ≠ 0 := by
      rw [heven_eq, Nat.mod_mod_of_dvd (2 * r) h3dvd]
      omega
    have hlayer := hdp w hw hwt
    have hvs := hlayer evenR heven_lt heven3 hgt
    have hev := validScore_even hw (by rw [← heven_eq]; exact hvs)
    exact validScore_mono (by linarith) (fun h => h) hev

theorem findLeafExact_sound {p q w tabD ubJ0 ubMaxJ maxKCap maxD d r : ℕ}
    {phi : Array Int} {coarse dp ubOdd : Array (Array Int)}
    {maxTailBonus : Int} {pow3 : Array Nat}
    (hpow3 : pow3 = pow3Array maxD)
    (hw : 1 ≤ w) (hwt : w + 1 ≤ tabD) (hwd : w + 1 ≤ d) (hdm : d ≤ maxD)
    (hr : r < 3 ^ d) (hr3 : r % 3 ≠ 0)
    (hdp : ∀ dd, 1 ≤ dd → dd ≤ tabD →
      LayerSound p q w phi coarse dd (dp.getD dd #[]) (decide (w + 1 ≤ dd)))
    (hrun : findLeafExact p q w tabD ubJ0 ubMaxJ maxKCap phi maxTailBonus dp ubOdd pow3 d r = none) :
    ValidScore p q w phi coarse d r (phiVal phi (r % 3 ^ w)) true := by
  subst hpow3
  unfold findLeafExact at hrun
  rw [pow3Array_getD_one (by omega : w ≤ maxD)] at hrun
  dsimp only [] at hrun
  by_cases hdle : d ≤ tabD
  · simp only [hdle, ↓reduceIte] at hrun
    by_cases hok : decide (NEG_INF < (dp.getD d #[]).getD r NEG_INF) &&
        decide (phiVal phi (r % 3 ^ w) ≤ (dp.getD d #[]).getD r NEG_INF)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hlayer := hdp d (by omega) hdle
      have hnonempty : decide (w + 1 ≤ d) = true := decide_eq_true hwd
      rw [hnonempty] at hlayer
      have hvs := hlayer r hr hr3 hok.1
      exact validScore_mono hok.2 (fun h => h) hvs
    · simp only [hok] at hrun
      cases hrun
  · simp only [hdle, ↓reduceIte] at hrun
    by_cases hub : ubAboveTab p q w ubJ0 ubMaxJ maxTailBonus ubOdd (pow3Array maxD) r (d - w) <
        phiVal phi (r % 3 ^ w)
    · simp only [hub, ↓reduceIte] at hrun
      split_ifs at hrun
    · simp only [hub, ↓reduceIte] at hrun
      rw [pow3Array_getD_one hdm, pow3Array_getD_one (by omega)] at hrun
      by_cases heq : d = tabD + 1
      · simp only [heq, ↓reduceIte] at hrun
        have heq_prev : d - 1 = tabD := by omega
        split_ifs at hrun with hloop_ok
        · have hstep : ∀ (nr nk ne : ℕ), nr < 3 ^ (d - 1) → nr % 3 ≠ 0 →
              (fun (nr nk ne : ℕ) =>
                let nextBest := (dp.getD tabD #[]).getD nr NEG_INF
                decide (NEG_INF < nextBest) &&
                  decide (phiVal phi (r % 3 ^ w) ≤
                    (q : ℤ) * (ne : ℤ) - (p : ℤ) * (nk : ℤ) + nextBest)) nr nk ne = true →
              ValidScore p q w phi coarse (d - 1) nr
                (phiVal phi (r % 3 ^ w) + (p : ℤ) * (nk : ℤ) - (q : ℤ) * (ne : ℤ)) false := by
            intro nr nk ne hnr hnr3 hbool
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbool
            have hlayer := hdp (d - 1) (by omega) (by omega)
            rw [← heq_prev] at hbool
            have hvs := hlayer nr hnr hnr3 hbool.1
            exact validScore_mono (by linarith) (fun h => by cases h) hvs
          rw [← heq] at hloop_ok
          have hloop := dfsEvenLoop_sound (by omega : 2 ≤ d) hr hstep hloop_ok
          exact validScore_mono (by simp) (fun h => h) hloop
      · simp only [heq, ↓reduceIte] at hrun
        split_ifs at hrun with hloop_ok
        · have hstep : ∀ (nr nk ne : ℕ), nr < 3 ^ (d - 1) → nr % 3 ≠ 0 →
              dfsExact p q w tabD ubJ0 ubMaxJ maxKCap (phiVal phi (r % 3 ^ w)) maxTailBonus dp ubOdd
                (pow3Array maxD) (d - 1) nr nk ne = true →
              ValidScore p q w phi coarse (d - 1) nr
                (phiVal phi (r % 3 ^ w) + (p : ℤ) * (nk : ℤ) - (q : ℤ) * (ne : ℤ)) false :=
            fun nr nk ne hnr hnr3 hrec =>
              dfsExact_sound rfl hwt hw (by omega) (by omega) hnr hnr3 hdp hrec
          have hloop := dfsEvenLoop_sound (by omega : 2 ≤ d) hr hstep hloop_ok
          exact validScore_mono (by simp) (fun h => h) hloop

theorem exploreSubtree_sound {p q w tabD ubJ0 ubMaxJ maxD maxKCap fuel r d minCheckD : ℕ}
    {phi : Array Int} {coarse dp ubOdd : Array (Array Int)}
    {maxTailBonus : Int} {pow3 : Array Nat}
    (hpow3 : pow3 = pow3Array maxD)
    (hvalid : ValidCoarseTable w phi coarse)
    (hw : 1 ≤ w) (hwt : w + 1 ≤ tabD) (hwd : w ≤ d) (hdm : d ≤ maxD)
    (hr : r < 3 ^ d) (hr3 : r % 3 ≠ 0)
    (hdp : ∀ dd, 1 ≤ dd → dd ≤ tabD →
      LayerSound p q w phi coarse dd (dp.getD dd #[]) (decide (w + 1 ≤ dd)))
    (hrun : exploreSubtree p q w tabD ubJ0 ubMaxJ maxD maxKCap phi maxTailBonus dp ubOdd pow3
      r d minCheckD fuel = true) :
    ∀ a : ℕ, 5 ≤ a → a % 3 ≠ 0 → a % 3 ^ d = r → HasGoodStep p q w phi a := by
  subst hpow3
  induction fuel generalizing r d minCheckD with
  | zero => simp [exploreSubtree] at hrun
  | succ fuel ih =>
    dsimp only [exploreSubtree] at hrun
    set nextMinD? : Option ℕ :=
      if minCheckD ≤ d then
        if d = w then
          if findLeafRoot p q w phi dp (pow3Array maxD) r then none else some (d + 1)
        else
          findLeafExact p q w tabD ubJ0 ubMaxJ maxKCap phi maxTailBonus dp ubOdd (pow3Array maxD) d r
      else some minCheckD
    cases hmatch : nextMinD? with
    | none =>
      have hleaf : ValidScore p q w phi coarse d r (phiVal phi (r % 3 ^ w)) true := by
        dsimp only [nextMinD?] at hmatch
        by_cases hmin : minCheckD ≤ d
        · simp only [hmin, ↓reduceIte] at hmatch
          by_cases hdw : d = w
          · simp only [hdw, ↓reduceIte] at hmatch
            have hrw : r < 3 ^ w := by rw [← hdw]; exact hr
            by_cases hroot : findLeafRoot p q w phi dp (pow3Array maxD) r = true
            · have hvs := findLeafRoot_sound rfl hw (by omega : w ≤ maxD) hrw hr3 hdp (by omega) hroot
              simpa [← hdw] using hvs
            · simp only [hroot] at hmatch
              cases hmatch
          · simp only [hdw, ↓reduceIte] at hmatch
            exact findLeafExact_sound rfl hw hwt (by omega) hdm hr hr3 hdp hmatch
        · simp only [hmin, ↓reduceIte] at hmatch
          cases hmatch
      exact validScore_to_hasGoodStep hvalid hw hwd hleaf
    | some nextMinD =>
      rw [hmatch] at hrun
      dsimp only [] at hrun
      by_cases hmd : maxD ≤ d
      · simp only [hmd, ↓reduceIte] at hrun
        cases hrun
      · simp only [hmd, ↓reduceIte] at hrun
        simp only [Bool.and_eq_true] at hrun
        obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hrun
        rw [pow3Array_getD_one hdm] at hc1 hc2
        intro a ha5 ha3 hmod
        have hdecomp := mod_pow_succ_decomp a d
        rw [hmod] at hdecomp
        set q3 := (a / 3 ^ d) % 3
        have hq3_lt : q3 < 3 := Nat.mod_lt _ (by decide)
        have h3dvd : 3 ∣ 3 ^ (d + 1) := dvd_pow_self 3 (by omega)
        have hpow_succ : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
        rcases (by omega : q3 = 0 ∨ q3 = 1 ∨ q3 = 2) with hq0 | hq1 | hq2
        · have hmod' : a % 3 ^ (d + 1) = r := by rw [hq0] at hdecomp; simpa using hdecomp
          exact ih (by omega) (by omega) (by omega) hr3 hc0 a ha5 ha3 hmod'
        · have hmod' : a % 3 ^ (d + 1) = r + 3 ^ d := by
            rw [hq1] at hdecomp; simpa using hdecomp
          have hr'3 : (r + 3 ^ d) % 3 ≠ 0 := by
            have h1 := Nat.mod_mod_of_dvd a h3dvd
            rw [hmod'] at h1
            omega
          exact ih (by omega) (by omega) (by omega) hr'3 hc1 a ha5 ha3 hmod'
        · have hmod' : a % 3 ^ (d + 1) = r + 2 * 3 ^ d := by
            rw [hq2] at hdecomp; simpa [Nat.mul_comm] using hdecomp
          have hr'3 : (r + 2 * 3 ^ d) % 3 ≠ 0 := by
            have h1 := Nat.mod_mod_of_dvd a h3dvd
            rw [hmod'] at h1
            omega
          exact ih (by omega) (by omega) (by omega) hr'3 hc2 a ha5 ha3 hmod'

theorem verifyRoot_sound {p q w tabD ubJ0 ubMaxJ maxD maxKCap r : ℕ}
    {phi : Array Int} {coarse dp ubOdd : Array (Array Int)}
    {maxTailBonus : Int} {pow3 : Array Nat}
    (hpow3 : pow3 = pow3Array maxD)
    (hvalid : ValidCoarseTable w phi coarse)
    (hw : 1 ≤ w) (hwt : w + 1 ≤ tabD) (hwm : w ≤ maxD)
    (hr : r < 3 ^ w) (hr3 : r % 3 ≠ 0)
    (hdp : ∀ dd, 1 ≤ dd → dd ≤ tabD →
      LayerSound p q w phi coarse dd (dp.getD dd #[]) (decide (w + 1 ≤ dd)))
    (hrun : verifyRoot p q w tabD ubJ0 ubMaxJ maxD maxKCap phi maxTailBonus dp ubOdd pow3 r = true) :
    ∀ a : ℕ, 5 ≤ a → a % 3 ≠ 0 → a % 3 ^ w = r → HasGoodStep p q w phi a := by
  subst hpow3
  unfold verifyRoot at hrun
  rw [pow3Array_getD_one hwm] at hrun
  dsimp only [] at hrun
  by_cases hinact : phiVal phi r ≤ phiVal phi ((2 * r) % 3 ^ w) - (p : ℤ)
  · intro a ha5 ha3 hmod
    obtain ⟨hb5, hb3, _, hTb, hbmod⟩ := step_even_ok ha5 ha3 hw hmod
    refine ⟨applyStep .even a, 1, hb5, hb3, le_refl 1, ?_, ?_, ?_⟩
    · simpa [Function.iterate_one] using hTb
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hb5
    · have hones : onesCount (applyStep .even a) 1 = 0 := by
        have hodd_ne : applyStep .even a % 2 ≠ 1 := by
          dsimp [applyStep]
          omega
        simp [onesCount, hodd_ne]
      rw [hones, hmod, hbmod]
      simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_add]
      linarith
  · simp only [hinact, ↓reduceIte] at hrun
    exact exploreSubtree_sound rfl hvalid hw hwt (le_refl w) hwm hr hr3 hdp hrun

theorem verifyCoarseAll_sound {p q w : ℕ} {phi : Array Int} {tabD ubD maxD maxKCap : ℕ}
    (h : verifyCoarseAll p q w phi tabD ubD maxD maxKCap = true) :
    ∀ a : ℕ, 5 ≤ a → a % 3 ≠ 0 → HasGoodStep p q w phi a := by
  unfold verifyCoarseAll at h
  by_cases hparams :
      (1 ≤ w && 1 ≤ p && p < q && w + 1 ≤ tabD && tabD ≤ ubD && tabD ≤ maxD && maxD ≤ 60) = true
  · simp only [hparams, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hparams
    obtain ⟨⟨⟨⟨⟨⟨hw1, _⟩, _⟩, hwt⟩, _⟩, htm⟩, _⟩ := hparams
    by_cases hcoarse : checkCoarseTable w phi (computeCoarse w phi) = true
    · simp only [hcoarse, ↓reduceIte] at h
      have hvalid : ValidCoarseTable w phi (computeCoarse w phi) := checkCoarseTable_sound hcoarse
      have hpow_w : (pow3Array maxD).getD w 1 = 3 ^ w := pow3Array_getD_one (by omega)
      rw [hpow_w, allBelow_iff] at h
      have hdp := (buildDPExactAux_spec (p := p) (q := q) (w := w) (tabD := tabD) (maxD := maxD)
        (phi := phi) (coarse := computeCoarse w phi) rfl (by omega : tabD ≤ maxD)).2
      intro a ha5 ha3
      have hlt : a % 3 ^ w < 3 ^ w := Nat.mod_lt _ (pow_pos (by decide) w)
      have h3dvd : 3 ∣ 3 ^ w := dvd_pow_self 3 (by omega)
      have hcop : (a % 3 ^ w) % 3 ≠ 0 := by
        have h1 := Nat.mod_mod_of_dvd a h3dvd
        omega
      have hall := h (a % 3 ^ w) hlt
      simp only [eq_true hcop, ↓reduceIte] at hall
      exact verifyRoot_sound rfl hvalid hw1 hwt (by omega) hlt hcop hdp hall a ha5 ha3 rfl
    · simp only [hcoarse] at h
      cases h
  · simp only [hparams] at h
    cases h

/-- End-to-end theorem from `verifyCoarseAll`, an anchor witness, and log-denominator inequality. -/
theorem infinitely_many_of_verifyCoarseAll
    {p q w tabD ubD maxD maxKCap a0 k0 e0 : ℕ} {maxPhi : Int}
    {phi : Array Int} {c : ℝ}
    (hw : 1 ≤ w)
    (ha05 : 5 ≤ a0) (ha03 : a0 % 3 ≠ 0)
    (hreach0 : ReachesOneIn a0 k0) (hones0 : onesCount a0 k0 = e0)
    (hk0 : 1 ≤ k0)
    (hmaxPhi : ∀ r, r < 3 ^ w → r % 3 ≠ 0 → phiVal phi r ≤ maxPhi)
    (hanchor : (p : ℤ) * (k0 : ℤ) + maxPhi ≤ (q : ℤ) * (e0 : ℤ) + phiVal phi (a0 % 3 ^ w))
    (hcert : verifyCoarseAll p q w phi tabD ubD maxD maxKCap = true)
    (hdenom : (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2)
    (hc : c ≤ (q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1, ReachesOneIn n k ∧ c * Real.log (n : ℝ) ≤ (k : ℝ) :=
  infinitely_many_explicit_const_of_potential
    hw ha05 ha03 hreach0 hones0 hk0 hmaxPhi hanchor (verifyCoarseAll_sound hcert) hdenom hc

-- Pure-kernel (`by decide`, zero `native_decide`) smoke test of `verifyCoarseAll` for `1/4` (`w = 1`).
set_option maxRecDepth 8192 in
theorem verifyCoarseAll_smoke_1_4 :
    verifyCoarseAll 1 4 1 #[0, 0, 0] 2 2 2 10 = true := by
  decide

end CollatzStoppingTime
