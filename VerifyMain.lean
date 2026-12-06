/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzVerifierCore
import CollatzVerifierCore.Potentials

/-!
# Standalone Lean 4 Certificate Verifier (`lake exe verify`)

Executes the proven-sound `CollatzVerifierCore` checker natively over:
- `14/29` (Applegate–Lagarias `6.1431 ln n`, `w = 3`)
- `1/2` (Amano `6.9521 ln n`, `w = 6`)
- `15/29` (`> 8 ln n` world record, `w = 5`)

Supports parallel `Task.spawn` verification over coprime roots `r < 3^w`, `--serial`
(`verifyCoarseAll` directly), and `--root <r>` for single-subtree checks/benchmarks.
-/

open CollatzStoppingTime

structure TargetSpec where
  name : String
  p : Nat
  q : Nat
  w : Nat
  phi : Array Int
  tabD : Nat
  ubD : Nat
  maxD : Nat
  maxKCap : Nat

def findSpec? (target : String) : Option TargetSpec :=
  match target with
  | "14/29" => some ⟨"14/29", 14, 29, 3, phi_14_29, 12, 12, 26, 46⟩
  | "1/2"   => some ⟨"1/2",   1,  2,  6, phi_1_2,   13, 13, 33, 55⟩
  | "15/29" => some ⟨"15/29", 15, 29, 5, phi_15_29, 13, 13, 44, 74⟩
  | _       => none

structure CliOpts where
  target : Option String := none
  serial : Bool := false
  root : Option Nat := none
  tabD : Option Nat := none
  ubD : Option Nat := none
  maxD : Option Nat := none
  maxKCap : Option Nat := none

def parseArgs : List String → Except String CliOpts
  | [] => .ok {}
  | "--serial" :: rest => do
    let opts ← parseArgs rest
    pure { opts with serial := true }
  | "--root" :: val :: rest => do
    match val.toNat? with
    | some r =>
      let opts ← parseArgs rest
      pure { opts with root := some r }
    | none => .error s!"invalid --root value: {val}"
  | "--tabD" :: val :: rest => do
    match val.toNat? with
    | some d =>
      let opts ← parseArgs rest
      pure { opts with tabD := some d }
    | none => .error s!"invalid --tabD value: {val}"
  | "--ubD" :: val :: rest => do
    match val.toNat? with
    | some d =>
      let opts ← parseArgs rest
      pure { opts with ubD := some d }
    | none => .error s!"invalid --ubD value: {val}"
  | "--maxD" :: val :: rest => do
    match val.toNat? with
    | some d =>
      let opts ← parseArgs rest
      pure { opts with maxD := some d }
    | none => .error s!"invalid --maxD value: {val}"
  | "--maxKCap" :: val :: rest => do
    match val.toNat? with
    | some k =>
      let opts ← parseArgs rest
      pure { opts with maxKCap := some k }
    | none => .error s!"invalid --maxKCap value: {val}"
  | arg :: rest =>
    if arg.startsWith "-" then .error s!"unknown flag or missing value: {arg}"
    else do
      let opts ← parseArgs rest
      match opts.target with
      | none => pure { opts with target := some arg }
      | some prev => .error s!"unexpected extra target '{arg}' (already saw '{prev}')"

def usage : String :=
  "Usage: lake exe verify <14/29|1/2|15/29> [--serial] [--root <r>] [--tabD <d>] [--ubD <d>] [--maxD <d>] [--maxKCap <k>]"

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"Error: {e}"
      IO.eprintln usage
      return 1
  let some targetName := opts.target | do
    IO.eprintln usage
    return 1
  let some baseSpec := findSpec? targetName | do
    IO.eprintln s!"Unknown target '{targetName}'."
    IO.eprintln usage
    return 1
  let spec : TargetSpec := {
    baseSpec with
    tabD := opts.tabD.getD baseSpec.tabD
    ubD := opts.ubD.getD baseSpec.ubD
    maxD := opts.maxD.getD baseSpec.maxD
    maxKCap := opts.maxKCap.getD baseSpec.maxKCap
  }
  if !(1 ≤ spec.w && 1 ≤ spec.p && spec.p < spec.q && spec.w + 1 ≤ spec.tabD &&
      spec.tabD ≤ spec.ubD && spec.tabD ≤ spec.maxD && spec.maxD ≤ 60) then
    IO.eprintln s!"Invalid parameters for {spec.name}: w={spec.w} tabD={spec.tabD} ubD={spec.ubD} maxD={spec.maxD}"
    return 1
  let t0 ← IO.monoMsNow
  if opts.serial then
    let ok := verifyCoarseAll spec.p spec.q spec.w spec.phi spec.tabD spec.ubD spec.maxD spec.maxKCap
    let t1 ← IO.monoMsNow
    let status := if ok then "PASS" else "FAIL"
    IO.println s!"[{spec.name} serial] tabD={spec.tabD} ubD={spec.ubD} maxD={spec.maxD} maxKCap={spec.maxKCap} time={t1 - t0}ms status={status}"
    return if ok then 0 else 1
  let coarse := computeCoarse spec.w spec.phi
  if !checkCoarseTable spec.w spec.phi coarse then
    let t1 ← IO.monoMsNow
    IO.eprintln s!"[{spec.name}] checkCoarseTable failed (time={t1 - t0}ms)"
    return 1
  let pow3 := pow3Array spec.maxD
  let rTab := min (spec.tabD - spec.w) (spec.tabD - 2)
  let ubJ0 := rTab + 1
  let ubMaxJ := spec.ubD - 1
  let maxTailBonus := computeMaxTailBonus spec.p spec.q spec.w spec.phi coarse pow3
  let dp := buildDPExact spec.p spec.q spec.w spec.tabD spec.phi coarse pow3
  let ubOdd := buildUbOdd spec.p spec.q ubJ0 ubMaxJ pow3
  let modW := pow3.getD spec.w 1
  match opts.root with
  | some r =>
    if r ≥ modW || r % 3 = 0 then
      IO.eprintln s!"Invalid root r={r} for mod 3^{spec.w}={modW} (must be < {modW} and coprime to 3)"
      return 1
    let ok := verifyRoot spec.p spec.q spec.w spec.tabD ubJ0 ubMaxJ spec.maxD spec.maxKCap
      spec.phi maxTailBonus dp ubOdd pow3 r
    let t1 ← IO.monoMsNow
    let status := if ok then "PASS" else "FAIL"
    IO.println s!"[{spec.name} root={r}] tabD={spec.tabD} ubD={spec.ubD} maxD={spec.maxD} maxKCap={spec.maxKCap} time={t1 - t0}ms status={status}"
    return if ok then 0 else 1
  | none =>
    let mut roots : Array Nat := #[]
    for r in [0:modW] do
      if r % 3 ≠ 0 then
        roots := roots.push r
    let tasks ← roots.mapM fun r => do
      let t ← IO.asTask (prio := .default) do
        pure (verifyRoot spec.p spec.q spec.w spec.tabD ubJ0 ubMaxJ spec.maxD spec.maxKCap
          spec.phi maxTailBonus dp ubOdd pow3 r)
      pure (r, t)
    let mut ok := true
    let mut failedRoots : Array Nat := #[]
    for (r, t) in tasks do
      match ← IO.wait t with
      | .ok true => pure ()
      | .ok false =>
        ok := false
        failedRoots := failedRoots.push r
      | .error _ =>
        ok := false
        failedRoots := failedRoots.push r
    let t1 ← IO.monoMsNow
    let status := if ok then "PASS" else s!"FAIL(roots={failedRoots.toList})"
    IO.println s!"[{spec.name} parallel] roots={roots.size} tabD={spec.tabD} ubD={spec.ubD} maxD={spec.maxD} maxKCap={spec.maxKCap} time={t1 - t0}ms status={status}"
    return if ok then 0 else 1
