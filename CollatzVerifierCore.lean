/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/

/-!
# Collatz Verifier Core (Zero-Mathlib Precompiled Computational Kernel)

Pure Lean `Init` computational definitions extracted from `PotentialCert` and `DPVerifier` so
`CollatzVerifierCore` can be built with `precompileModules = true` (native C `.dylib`),
giving fast `native_decide` proofs and native CLI verification without precompiling Mathlib.
-/

namespace CollatzStoppingTime

/-- Potential lookup at index `r` (defaulting to `0` out of bounds). -/
def phiVal (phi : Array Int) (r : Nat) : Int :=
  phi.getD r 0

/-- Build layer `d` of the coarse potential table from layer `d + 1`. -/
def buildCoarseLayerLoop (m : Nat) (next acc : Array Int) : Nat → Array Int
  | 0 => acc
  | r + 1 =>
    let acc' :=
      if r % 3 ≠ 0 then
        let v0 := phiVal next r
        let v1 := phiVal next (r + m)
        let v2 := phiVal next (r + 2 * m)
        acc.set! r (min v0 (min v1 v2))
      else acc
    buildCoarseLayerLoop m next acc' r

/-- Compute layer `d` of the coarse potential table from layer `d + 1`. -/
def buildCoarseLayer (m : Nat) (next : Array Int) : Array Int :=
  buildCoarseLayerLoop m next (Array.replicate m (0 : Int)) m

/-- Recursive loop computing layers `1..w-1` of the coarse potential table. -/
def computeCoarseLoop (coarse : Array (Array Int)) : Nat → Array (Array Int)
  | 0 => coarse
  | d + 1 =>
    let m := 3 ^ (d + 1)
    let next := coarse.getD (d + 2) #[]
    let coarse' := coarse.set! (d + 1) (buildCoarseLayer m next)
    computeCoarseLoop coarse' d

/-- Build the coarse potential table `coarse[0..w]` from `phi` (`size = 3^w`). -/
def computeCoarse (w : Nat) (phi : Array Int) : Array (Array Int) :=
  let coarse0 := (Array.replicate (w + 1) #[]).set! w phi
  computeCoarseLoop coarse0 (w - 1)

/-- Recursive check of `f` on `0, 1, ..., n - 1`. -/
def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allBelow k f && f k

/-- Decidable validator for `ValidCoarseTable`. -/
def checkCoarseTable (w : Nat) (phi : Array Int) (coarse : Array (Array Int)) : Bool :=
  decide (phi.size = 3 ^ w) &&
  decide (coarse.size = w + 1) &&
  allBelow (3 ^ w) (fun r =>
    if r % 3 ≠ 0 then decide (phiVal (coarse.getD w #[]) r ≤ phiVal phi r) else true) &&
  allBelow w (fun d =>
    if 1 ≤ d then
      let m := 3 ^ d
      let cur := coarse.getD d #[]
      let nxt := coarse.getD (d + 1) #[]
      allBelow m (fun r =>
        if r % 3 ≠ 0 then
          let v := phiVal cur r
          decide (v ≤ phiVal nxt r) &&
          decide (v ≤ phiVal nxt (r + m)) &&
          decide (v ≤ phiVal nxt (r + 2 * m))
        else true)
    else true)

/-- Sentinel representing unreachable states in the DP tables. -/
def NEG_INF : Int := -1000000000

/-- Precomputed powers `3^0, 3^1, ..., 3^maxD` built via `Array.push`. -/
def pow3Array : Nat → Array Nat
  | 0 => #[1]
  | n + 1 =>
    let prev := pow3Array n
    prev.push (prev.getD n 1 * 3)

/-- Single odd-step DP relaxation at index `r` (mod `3^d`) from layer `d - 1`. -/
def relaxOddStep (p q mPrev : Nat) (prev layer : Array Int) (r : Nat) : Array Int :=
  if r % 3 = 2 then
    let nr0 := (2 * r - 1) / 3
    let nr := if nr0 ≥ mPrev then nr0 - mPrev else nr0
    if nr % 3 ≠ 0 then
      let pv := prev.getD nr NEG_INF
      if NEG_INF < pv then
        let cand := pv + (q : Int) - (p : Int)
        let cur := layer.getD r NEG_INF
        if cur < cand then layer.set! r cand else layer
      else layer
    else layer
  else layer

/-- Tail-recursive loop applying `relaxOddStep` over `r = 3*k + 2` for `k < count`. -/
def relaxOddLoop (p q mPrev : Nat) (prev acc : Array Int) : Nat → Array Int
  | 0 => acc
  | k + 1 =>
    let r := 3 * k + 2
    relaxOddLoop p q mPrev prev (relaxOddStep p q mPrev prev acc r) k

/-- Single even-step DP relaxation updating `c` from `nxt = (2 * c) % 3^d`. -/
def relaxEvenStep (p : Nat) (layer : Array Int) (c nxt : Nat) : Array Int :=
  let nv := layer.getD nxt NEG_INF
  if NEG_INF < nv then
    let cand := nv - (p : Int)
    let cur := layer.getD c NEG_INF
    if cur < cand then layer.set! c cand else layer
  else layer

/-- Tail-recursive doubling-cycle reverse sweep for even-step DP propagation. -/
def relaxEvenCycleLoop (p m : Nat) (acc : Array Int) (c : Nat) : Nat → Array Int
  | 0 => acc
  | rem + 1 =>
    let nxt := (2 * c) % m
    let acc' := if c < m ∧ c % 3 ≠ 0 then relaxEvenStep p acc c nxt else acc
    let prevC := if c % 2 = 0 then c / 2 else (c + m) / 2
    relaxEvenCycleLoop p m acc' prevC rem

/-- Initialize a DP layer `1 ≤ d ≤ w` from `coarse[d]`, masking out multiples of `3`. -/
def initCoarseLayerLoop (src acc : Array Int) (r m : Nat) : Nat → Array Int
  | 0 => acc
  | fuel + 1 =>
    if r < m then
      let acc' := if r % 3 ≠ 0 then acc.set! r (phiVal src r) else acc
      initCoarseLayerLoop src acc' (r + 1) m fuel
    else acc

/-- Build exact DP layers `dp[1..=targetD]` (slot `0` unused `#[]`). -/
def buildDPExactAux (p q w : Nat) (phi : Array Int) (coarse : Array (Array Int))
    (pow3 : Array Nat) : Nat → Array (Array Int)
  | 0 => #[#[]]
  | d + 1 =>
    let prevAll := buildDPExactAux p q w phi coarse pow3 d
    let m := pow3.getD (d + 1) 1
    let mPrev := pow3.getD d 1
    let prevLayer := prevAll.getD d #[]
    let initLayer :=
      if d + 1 ≤ w then
        initCoarseLayerLoop (coarse.getD (d + 1) #[]) (Array.replicate m NEG_INF) 0 m m
      else Array.replicate m NEG_INF
    let afterOdd :=
      if 1 ≤ d then relaxOddLoop p q mPrev prevLayer initLayer mPrev else initLayer
    let cycLen := 2 * m / 3
    let cInit := (1 + m) / 2
    let pass1 := relaxEvenCycleLoop p m afterOdd cInit cycLen
    let pass2 := relaxEvenCycleLoop p m pass1 cInit cycLen
    prevAll.push pass2

/-- Exact DP score table `dp[1..=tabD]`. -/
def buildDPExact (p q w tabD : Nat) (phi : Array Int) (coarse : Array (Array Int))
    (pow3 : Array Nat) : Array (Array Int) :=
  buildDPExactAux p q w phi coarse pow3 tabD

/-- Maximum coprime entry in `arr[0..n)`. -/
def maxCoprimeValLoop (arr : Array Int) (best : Int) : Nat → Int
  | 0 => best
  | r + 1 =>
    let best' := if r % 3 ≠ 0 then max best (phiVal arr r) else best
    maxCoprimeValLoop arr best' r

/-- Coarse tail bonus accumulator for search pruning. -/
def maxCoarseBonusLoop (p q w : Nat) (coarse : Array (Array Int)) (pow3 : Array Nat)
    (best : Int) : Nat → Int
  | 0 => best
  | d + 1 =>
    if 1 ≤ d + 1 then
      let delta : Int := (w - (d + 1) : Nat)
      let layer := coarse.getD (d + 1) #[]
      let m := pow3.getD (d + 1) 1
      let maxC := maxCoprimeValLoop layer 0 m
      let cand := delta * ((q : Int) - (p : Int)) + maxC
      maxCoarseBonusLoop p q w coarse pow3 (max best cand) d
    else best

/-- Compute `max_tail_bonus` matching `build_subset_tables` (search pruning guidance only). -/
def computeMaxTailBonus (p q w : Nat) (phi : Array Int) (coarse : Array (Array Int))
    (pow3 : Array Nat) : Int :=
  let mW := pow3.getD w 1
  let best0 := maxCoprimeValLoop phi 0 mW
  maxCoarseBonusLoop p q w coarse pow3 best0 (w - 1)

/-- Loop building `ub_odd` layers up to `ubMaxJ`. -/
def buildUbOddLoop (p q ubJ0 ubMaxJ j : Nat) (pow3 : Array Nat)
    (prev : Array Int) (out : Array (Array Int)) : Nat → Array (Array Int)
  | 0 => out
  | rem + 1 =>
    if j ≤ ubMaxJ then
      let m := pow3.getD (j + 1) 1
      let mPrev := m / 3
      let afterOdd := relaxOddLoop p q mPrev prev (Array.replicate m NEG_INF) mPrev
      let cycLen := 2 * m / 3
      let cInit := (1 + m) / 2
      let pass1 := relaxEvenCycleLoop p m afterOdd cInit cycLen
      let pass2 := relaxEvenCycleLoop p m pass1 cInit cycLen
      let out' := if ubJ0 ≤ j then out.push pass2 else out
      buildUbOddLoop p q ubJ0 ubMaxJ (j + 1) pow3 pass2 out' rem
    else out

/-- Compute `ub_odd` upper-bound tables (search pruning guidance only; never relied upon for soundness). -/
def buildUbOdd (p q ubJ0 ubMaxJ : Nat) (pow3 : Array Nat) : Array (Array Int) :=
  if ubMaxJ < ubJ0 then #[]
  else buildUbOddLoop p q ubJ0 ubMaxJ 1 pow3 #[0, 0, 0] (Array.mkEmpty (ubMaxJ - ubJ0 + 1)) ubMaxJ

/-- Inner loop for `ubAboveTab`. -/
def ubAboveTabLoop (ubJ0 rJ1 : Nat) (maxTailBonus : Int) (ubOdd : Array (Array Int))
    (pow3 : Array Nat) (t : Nat) (best : Int) : Nat → Int
  | 0 => best
  | rem + 1 =>
    let modT := pow3.getD (t + 1) 1
    let idx := rJ1 % modT
    let layer := ubOdd.getD (t - ubJ0) #[]
    let best' := max best (layer.getD idx NEG_INF + maxTailBonus)
    ubAboveTabLoop ubJ0 rJ1 maxTailBonus ubOdd pow3 (t + 1) best' rem

/-- Upper bound above `tabD` for pruning deep subtrees (soundness does not depend on it). -/
def ubAboveTab (p q _w ubJ0 ubMaxJ : Nat) (maxTailBonus : Int) (ubOdd : Array (Array Int))
    (pow3 : Array Nat) (curR rem : Nat) : Int :=
  if ubMaxJ < ubJ0 ∨ rem < ubJ0 then
    maxTailBonus + ((q : Int) - (p : Int)) * (rem : Int)
  else
    let j1 := min rem ubMaxJ
    let modJ1 := pow3.getD (j1 + 1) 1
    let rJ1 := curR % modJ1
    let bestLoop :=
      ubAboveTabLoop ubJ0 rJ1 maxTailBonus ubOdd pow3 ubJ0 NEG_INF (j1 - ubJ0)
    let layerJ1 := ubOdd.getD (j1 - ubJ0) #[]
    let cand :=
      layerJ1.getD rJ1 NEG_INF + ((q : Int) - (p : Int)) * ((rem - j1 : Nat) : Int) + maxTailBonus
    max bestLoop cand

/-- Inner even-padding + odd-branching loop parameterized by `stepFn`,
making `dfsExact` and `findLeafExact` share one soundness proof. -/
def dfsEvenLoop (p : Nat) (phiIn budget : Int) (maxKCap : Nat)
    (curPow prevPow : Nat) (stepFn : Nat → Nat → Nat → Bool)
    (k e m rM : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if (p : Int) * ((k + m : Nat) : Int) ≤ budget && k + m + 1 ≤ maxKCap then
      let hit :=
        if rM % 3 = 2 then
          let nr0 := (2 * rM - 1) / 3
          let nr := if nr0 ≥ prevPow then nr0 - prevPow else nr0
          if nr % 3 ≠ 0 then
            stepFn nr (k + m + 1) (e + 1)
          else false
        else false
      if hit then true
      else
        let rNext := if rM + rM ≥ curPow then rM + rM - curPow else rM + rM
        dfsEvenLoop p phiIn budget maxKCap curPow prevPow stepFn k e (m + 1) rNext fuel
    else false

/-- Exact DP-backed DFS for subtrees above `tabD`. Recurses structurally on `curD`. -/
def dfsExact (p q w tabD ubJ0 ubMaxJ maxKCap : Nat) (phiIn maxTailBonus : Int)
    (dp ubOdd : Array (Array Int)) (pow3 : Array Nat) :
    Nat → Nat → Nat → Nat → Bool
  | curD, curR, k, e =>
    if curD ≤ tabD then
      let best := (dp.getD curD #[]).getD curR NEG_INF
      decide (NEG_INF < best) &&
        decide (phiIn ≤ (q : Int) * (e : Int) - (p : Int) * (k : Int) + best)
    else
      let rem := curD - w
      let ub := ubAboveTab p q w ubJ0 ubMaxJ maxTailBonus ubOdd pow3 curR rem
      if (q : Int) * (e : Int) - (p : Int) * (k : Int) + ub < phiIn then
        false
      else
        let budget := ((q : Int) - (p : Int)) * (rem : Int) + (q : Int) * (e : Int) + maxTailBonus - phiIn
        let curPow := pow3.getD curD 1
        let prevPow := pow3.getD (curD - 1) 1
        let stepFn : Nat → Nat → Nat → Bool :=
          if curD = tabD + 1 then
            let dpLayer := dp.getD tabD #[]
            fun nr nk ne =>
              let nextBest := dpLayer.getD nr NEG_INF
              decide (NEG_INF < nextBest) &&
                decide (phiIn ≤ (q : Int) * (ne : Int) - (p : Int) * (nk : Int) + nextBest)
          else
            match curD with
            | 0 => fun _ _ _ => false
            | prevD + 1 => fun nr nk ne =>
              dfsExact p q w tabD ubJ0 ubMaxJ maxKCap phiIn maxTailBonus dp ubOdd pow3
                prevD nr nk ne
        dfsEvenLoop p phiIn budget maxKCap curPow prevPow stepFn k e 0 curR maxKCap

/-- Root leaf check at `d = w`: tests 1 `.odd` step into `dp[w-1]` (if `w ≥ 2`) or 1 `.even` step into `dp[w]`. -/
def findLeafRoot (p q w : Nat) (phi : Array Int) (dp : Array (Array Int)) (pow3 : Array Nat)
    (r : Nat) : Bool :=
  let modW := pow3.getD w 1
  let phiIn := phiVal phi r
  let oddOk :=
    if 2 ≤ w && r % 3 = 2 then
      let mPrev := pow3.getD (w - 1) 1
      let nr0 := (2 * r - 1) / 3
      let nr := if nr0 ≥ mPrev then nr0 - mPrev else nr0
      if nr % 3 ≠ 0 then
        let best := (dp.getD (w - 1) #[]).getD nr NEG_INF
        decide (NEG_INF < best) && decide (phiIn ≤ ((q : Int) - (p : Int)) + best)
      else false
    else false
  if oddOk then true
  else
    let evenR := if r + r ≥ modW then r + r - modW else r + r
    let best := (dp.getD w #[]).getD evenR NEG_INF
    decide (NEG_INF < best) && decide (phiIn ≤ -(p : Int) + best)

/-- Node leaf check at `d > w`: returns `none` if closed as a valid leaf, `some nextMinD` to split. -/
def findLeafExact (p q w tabD ubJ0 ubMaxJ maxKCap : Nat) (phi : Array Int) (maxTailBonus : Int)
    (dp ubOdd : Array (Array Int)) (pow3 : Array Nat) (d r : Nat) : Option Nat :=
  let modW := pow3.getD w 1
  let sIn := r % modW
  let phiIn := phiVal phi sIn
  if d ≤ tabD then
    let best := (dp.getD d #[]).getD r NEG_INF
    if NEG_INF < best && phiIn ≤ best then none else some (d + 1)
  else
    let rem := d - w
    let ub := ubAboveTab p q w ubJ0 ubMaxJ maxTailBonus ubOdd pow3 r rem
    if ub < phiIn then
      if ubMaxJ ≤ rem then
        let deficit := phiIn - ub
        let qp := (q : Int) - (p : Int)
        let skip := if qp > 0 then ((deficit + qp - 1) / qp).toNat else 1
        some (d + max 1 skip)
      else some (d + 1)
    else
      let budget := ((q : Int) - (p : Int)) * (rem : Int) + maxTailBonus - phiIn
      let curPow := pow3.getD d 1
      let prevPow := pow3.getD (d - 1) 1
      let stepFn : Nat → Nat → Nat → Bool :=
        if d = tabD + 1 then
          let dpLayer := dp.getD tabD #[]
          fun nr nk ne =>
            let nextBest := dpLayer.getD nr NEG_INF
            decide (NEG_INF < nextBest) &&
              decide (phiIn ≤ (q : Int) * (ne : Int) - (p : Int) * (nk : Int) + nextBest)
        else
          fun nr nk ne =>
            dfsExact p q w tabD ubJ0 ubMaxJ maxKCap phiIn maxTailBonus dp ubOdd pow3
              (d - 1) nr nk ne
      if dfsEvenLoop p phiIn budget maxKCap curPow prevPow stepFn 0 0 0 r maxKCap then
        none
      else
        some (d + 1)

/-- Recursive subtree explorer modulo `3^d` up to `maxD`, with `minCheckD` skipping. -/
def exploreSubtree (p q w tabD ubJ0 ubMaxJ maxD maxKCap : Nat) (phi : Array Int) (maxTailBonus : Int)
    (dp ubOdd : Array (Array Int)) (pow3 : Array Nat)
    (r d minCheckD : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let nextMinD? : Option Nat :=
      if minCheckD ≤ d then
        if d = w then
          if findLeafRoot p q w phi dp pow3 r then none else some (d + 1)
        else
          findLeafExact p q w tabD ubJ0 ubMaxJ maxKCap phi maxTailBonus dp ubOdd pow3 d r
      else some minCheckD
    match nextMinD? with
    | none => true
    | some nextMinD =>
      if maxD ≤ d then false
      else
        let step := pow3.getD d 1
        exploreSubtree p q w tabD ubJ0 ubMaxJ maxD maxKCap phi maxTailBonus dp ubOdd pow3
          r (d + 1) nextMinD fuel &&
        exploreSubtree p q w tabD ubJ0 ubMaxJ maxD maxKCap phi maxTailBonus dp ubOdd pow3
          (r + step) (d + 1) nextMinD fuel &&
        exploreSubtree p q w tabD ubJ0 ubMaxJ maxD maxKCap phi maxTailBonus dp ubOdd pow3
          (r + 2 * step) (d + 1) nextMinD fuel

/-- Check a single root residue `r < 3^w` (`r % 3 ≠ 0`), using the `[.even]` shortcut when inactive. -/
def verifyRoot (p q w tabD ubJ0 ubMaxJ maxD maxKCap : Nat) (phi : Array Int) (maxTailBonus : Int)
    (dp ubOdd : Array (Array Int)) (pow3 : Array Nat) (r : Nat) : Bool :=
  let modW := pow3.getD w 1
  let nxt := (2 * r) % modW
  if phiVal phi r ≤ phiVal phi nxt - (p : Int) then
    true
  else
    exploreSubtree p q w tabD ubJ0 ubMaxJ maxD maxKCap phi maxTailBonus dp ubOdd pow3
      r w w (maxD - w + 1)

/-- Full certificate check for coarse-landing potential `phi` of width `w`. -/
def verifyCoarseAll (p q w : Nat) (phi : Array Int) (tabD ubD maxD maxKCap : Nat) : Bool :=
  if 1 ≤ w && 1 ≤ p && p < q && w + 1 ≤ tabD && tabD ≤ ubD && tabD ≤ maxD && maxD ≤ 60 then
    let coarse := computeCoarse w phi
    if checkCoarseTable w phi coarse then
      let pow3 := pow3Array maxD
      let rTab := min (tabD - w) (tabD - 2)
      let ubJ0 := rTab + 1
      let ubMaxJ := ubD - 1
      let maxTailBonus := computeMaxTailBonus p q w phi coarse pow3
      let dp := buildDPExact p q w tabD phi coarse pow3
      let ubOdd := buildUbOdd p q ubJ0 ubMaxJ pow3
      let modW := pow3.getD w 1
      allBelow modW (fun r =>
        if r % 3 ≠ 0 then
          verifyRoot p q w tabD ubJ0 ubMaxJ maxD maxKCap phi maxTailBonus dp ubOdd pow3 r
        else true)
    else false
  else false

end CollatzStoppingTime
