/-
Copyright (c) 2026 CollatzStoppingTime Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CollatzStoppingTime Contributors
-/
import CollatzStoppingTime.Certificate

/-!
# Verified Demo Stopping-Time Bounds

Machine-checked Applegate–Lagarias certificates for ones-ratios `1/3` (12 leaves,
`c ≈ 3.05864 ln n`) and `2/5` (276 leaves, `c ≈ 3.94163 ln n`), proving explicit
logarithmic total-stopping-time lower bounds for infinitely many positive integers `n`.
-/

set_option linter.style.longLine false

namespace CollatzStoppingTime

/-- Verified 12-leaf certificate for ones-ratio `1/3` (`max_d = 5`, `max_k = 12`). -/
def cert_1_3 : CertPair 1 3 where
  t1 :=
    (.split
      (.leaf [.even, .odd])
      (.leaf [.even, .odd])
      (.split
        (.leaf [.even, .even, .even, .odd, .even, .odd])
        (.leaf [.even, .even, .even, .odd, .even, .odd])
        (.split
          (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd])
          (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd])
          (.split
            (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd])
            (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd])
            (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd])))))
  t2 :=
    (.split
      (.leaf [.odd, .even])
      (.leaf [.even, .even, .odd])
      (.leaf [.odd, .even]))
  valid1 := by decide
  valid2 := by decide

/-- Verified 276-leaf certificate for ones-ratio `2/5` (`max_d = 11`, `max_k = 25`). -/
def cert_2_5 : CertPair 2 5 where
  t1 :=
    (.split
      (.leaf [.even, .odd])
      (.leaf [.even, .odd])
      (.split
        (.split
          (.split
            (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
            (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd])
            (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .odd]))
          (.split
            (.split
              (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .odd])
              (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .odd])
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .odd])
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd]))
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .odd]))))
            (.split
              (.split
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                    (.split
                      (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                      (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd, .odd])
                      (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd]))))
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd]))
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd]))
              (.split
                (.split
                  (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])))
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .odd])))
            (.split
              (.split
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd]))
                  (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd]))
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd]))
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd]))
                (.split
                  (.split
                    (.split
                      (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                      (.split
                        (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .odd, .even, .odd, .odd, .odd])
                        (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .odd, .even, .odd, .odd, .odd])
                        (.leaf [.even, .even, .even, .even, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .odd, .odd, .even, .even, .odd, .even, .odd, .odd, .odd]))
                      (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd]))
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .even, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .odd, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .odd, .odd, .odd, .odd]))))
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd]))
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd]))))
          (.split
            (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd])
            (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd])
            (.split
              (.split
                (.split
                  (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd])))
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd]))
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd])
                (.split
                  (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .even, .odd, .odd])
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd]))))
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd])))))
        (.split
          (.split
            (.split
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd]))
              (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .odd])
              (.leaf [.even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .odd]))
            (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
            (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd]))
          (.leaf [.even, .even, .even, .odd, .even, .odd, .odd])
          (.leaf [.even, .even, .even, .odd, .even, .odd, .odd]))
        (.split
          (.split
            (.split
              (.split
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd, .odd]))
                  (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])))
              (.split
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .odd])
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd, .even, .odd])))
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .odd]))
              (.split
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])))
            (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .odd])
            (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .odd]))
          (.split
            (.split
              (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd])
              (.split
                (.split
                  (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .odd])
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd])))
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd]))
              (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd]))
            (.split
              (.split
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .odd, .odd]))
              (.split
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .odd, .even, .odd])
                (.split
                  (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .even, .odd, .odd, .odd, .odd])
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd]))
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .odd, .even, .odd]))
              (.split
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])))
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])))
            (.split
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .odd]))
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .odd]))
              (.split
                (.split
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd]))
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd]))
                (.split
                  (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd]))
                  (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd]))
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd, .odd]))
                  (.split
                    (.split
                      (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                      (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                      (.split
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .odd, .even, .odd, .odd, .odd])
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .odd, .even, .odd, .odd, .odd])))
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .even, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .odd, .odd]))))))
          (.split
            (.split
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .odd, .even, .odd]))
                  (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd])
                  (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd]))
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd]))
              (.split
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .even, .odd, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                    (.split
                      (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd])
                      (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd])
                      (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])))))
              (.split
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                    (.split
                      (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .odd, .even, .odd, .odd, .odd])
                      (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .odd, .even, .odd, .odd, .odd])
                      (.split
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .even, .odd, .odd, .even, .even, .odd, .odd, .odd, .odd, .even, .odd])
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd]))))
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .even, .odd, .even, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd, .odd])))
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd, .odd]))
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                  (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd]))
                (.split
                  (.split
                    (.split
                      (.split
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd])
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd])
                        (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd, .even, .odd]))
                      (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                      (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd]))
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .even, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .odd])))))
            (.split
              (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
              (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .even, .odd, .odd])))
            (.split
              (.split
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .odd, .odd]))
              (.split
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .odd]))
              (.split
                (.split
                  (.split
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd]))
                  (.split
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd])
                    (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .even, .even, .odd, .odd, .even, .odd, .odd])))
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .even, .odd])
                (.leaf [.even, .even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .even, .odd, .even, .odd])))))))
  t2 :=
    (.split
      (.leaf [.odd, .even])
      (.split
        (.leaf [.even, .even, .odd, .even, .odd])
        (.leaf [.even, .even, .odd, .even, .odd])
        (.split
          (.split
            (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd])
            (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .odd])
            (.split
              (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
              (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
              (.split
                (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd]))))
          (.split
            (.leaf [.even, .even, .even, .even, .odd, .even, .even, .odd, .odd, .odd])
            (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .odd, .odd])
            (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .odd, .odd]))
          (.split
            (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd])
            (.split
              (.split
                (.leaf [.even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .odd])
                (.leaf [.even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .even, .even, .odd, .odd, .odd]))
              (.split
                (.leaf [.even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                (.leaf [.even, .even, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd])
                (.split
                  (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])
                  (.split
                    (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .even, .even, .odd, .odd, .odd, .even, .odd])
                    (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd])
                    (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .even, .odd, .even, .odd, .odd]))
                  (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .even, .even, .odd, .even, .odd, .even, .odd, .odd])))
              (.split
                (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .even, .even, .even, .even, .odd, .odd, .odd, .odd])
                (.leaf [.even, .even, .even, .even, .odd, .odd, .even, .even, .even, .odd, .even, .odd, .odd, .odd])))
            (.leaf [.even, .even, .odd, .even, .even, .even, .odd, .even, .odd, .odd]))))
      (.leaf [.odd, .even]))
  valid1 := by decide
  valid2 := by decide

private lemma denom_1_3 : (1 : ℝ) * Real.log 3 < (3 : ℝ) * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ (1 : ℕ)) < Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  exact h

private lemma denom_2_5 : (2 : ℝ) * Real.log 3 < (5 : ℝ) * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ (2 : ℕ)) < Real.log ((2 : ℝ) ^ (5 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  exact h

/-- Infinitely many integers `n` satisfy `σ_∞(n) ≥ (3 / (3 log 2 - log 3)) log n ≈ 3.0586 log n`. -/
theorem infinitely_many_stopping_time_1_3 :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1, ReachesOneIn n k ∧
      ((3 : ℝ) / ((3 : ℝ) * Real.log 2 - (1 : ℝ) * Real.log 3)) * Real.log (n : ℝ) ≤ (k : ℝ) :=
  infinitely_many_long_stopping_time cert_1_3 (by decide) denom_1_3

/-- Infinitely many integers `n` satisfy `σ_∞(n) ≥ (5 / (5 log 2 - 2 log 3)) log n ≈ 3.9416 log n`. -/
theorem infinitely_many_stopping_time_2_5 :
    ∀ N : ℕ, ∃ n ≥ N, ∃ k ≥ 1, ReachesOneIn n k ∧
      ((5 : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3)) * Real.log (n : ℝ) ≤ (k : ℝ) :=
  infinitely_many_long_stopping_time cert_2_5 (by decide) denom_2_5

end CollatzStoppingTime
