/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzStoppingTime.Basic
import CollatzStoppingTime.Certificate
import CollatzStoppingTime.DemoBound
import CollatzStoppingTime.PotentialCert
import CollatzStoppingTime.DPVerifier
import CollatzStoppingTime.Bounds.ApplegateLagarias
import CollatzStoppingTime.Bounds.Amano
import CollatzStoppingTime.Bounds.Record8

/-!
# Collatz Stopping Time

Root module importing the core Collatz stopping-time lower-bound theorems, multi-scale coarse
potential theory, proven-sound DP + pruned-DFS verifier, and verified/bridged bounds (`14/29`,
`1/2`, and `15/29` > `8 ln n`).
-/
