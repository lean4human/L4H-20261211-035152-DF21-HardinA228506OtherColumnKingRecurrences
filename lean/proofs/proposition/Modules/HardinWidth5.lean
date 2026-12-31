import HardinBridge

open scoped BigOperators

def hCoeff5 (i : Fin 6) : ℤ := ([2, 16, 1, -27, 1, 4] : List ℤ).getD i.val 0

def hT5_0 : List ℤ := [1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV5_0 : hVec 5 0 = hTable hT5_0 := by
  funext r
  exact (show ∀ r : HRow 5, hVec 5 0 r = hTable hT5_0 r from by decide +kernel) r

def hT5_1 : List ℤ := [13, 5, 3, 0, 4, 2, 0, 0, 3, 1, 1, 0, 0, 0, 0, 0, 5, 2, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV5_1 : hVec 5 1 = hTable hT5_1 := by
  change hStep (hVec 5 0) = hTable hT5_1
  rw [hV5_0]
  funext r
  exact (show ∀ r : HRow 5, hStep (hTable hT5_0) r = hTable hT5_1 r from by decide +kernel) r

def hT5_2 : List ℤ := [43, 27, 21, 0, 25, 18, 0, 0, 21, 13, 13, 0, 0, 0, 0, 0, 27, 17, 13, 0, 18, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV5_2 : hVec 5 2 = hTable hT5_2 := by
  change hStep (hVec 5 1) = hTable hT5_2
  rw [hV5_1]
  funext r
  exact (show ∀ r : HRow 5, hStep (hTable hT5_1) r = hTable hT5_2 r from by decide +kernel) r

def hT5_3 : List ℤ := [269, 134, 91, 0, 114, 70, 0, 0, 91, 43, 43, 0, 0, 0, 0, 0, 134, 68, 43, 0, 70, 43, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV5_3 : hVec 5 3 = hTable hT5_3 := by
  change hStep (hVec 5 2) = hTable hT5_3
  rw [hV5_2]
  funext r
  exact (show ∀ r : HRow 5, hStep (hTable hT5_2) r = hTable hT5_3 r from by decide +kernel) r

def hT5_4 : List ℤ := [1213, 678, 494, 0, 605, 403, 0, 0, 494, 269, 269, 0, 0, 0, 0, 0, 678, 383, 269, 0, 403, 269, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV5_4 : hVec 5 4 = hTable hT5_4 := by
  change hStep (hVec 5 3) = hTable hT5_4
  rw [hV5_3]
  funext r
  exact (show ∀ r : HRow 5, hStep (hTable hT5_3) r = hTable hT5_4 r from by decide +kernel) r

def hT5_5 : List ℤ := [6427, 3393, 2385, 0, 2952, 1891, 0, 0, 2385, 1213, 1213, 0, 0, 0, 0, 0, 3393, 1818, 1213, 0, 1891, 1213, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV5_5 : hVec 5 5 = hTable hT5_5 := by
  change hStep (hVec 5 4) = hTable hT5_5
  rw [hV5_4]
  funext r
  exact (show ∀ r : HRow 5, hStep (hTable hT5_4) r = hTable hT5_5 r from by decide +kernel) r

def hT5_6 : List ℤ := [31387, 17048, 12205, 0, 15031, 9820, 0, 0, 12205, 6427, 6427, 0, 0, 0, 0, 0, 17048, 9379, 6427, 0, 9820, 6427, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV5_6 : hVec 5 6 = hTable hT5_6 := by
  change hStep (hVec 5 5) = hTable hT5_6
  rw [hV5_5]
  funext r
  exact (show ∀ r : HRow 5, hStep (hTable hT5_5) r = hTable hT5_6 r from by decide +kernel) r

def hTables5 : List (List ℤ) := [hT5_0, hT5_1, hT5_2, hT5_3, hT5_4, hT5_5, hT5_6]
theorem hLookup5 (n : ℕ) (hn : n ≤ 6) : hVec 5 n = hTable (hTables5.getD n []) := by
  interval_cases n
  · exact hV5_0
  · exact hV5_1
  · exact hV5_2
  · exact hV5_3
  · exact hV5_4
  · exact hV5_5
  · exact hV5_6
theorem hRec5 : hRec 5 6 hCoeff5 :=
  hRec_ofCert 4 6 hCoeff5 (hCertifiedVector 5 6 hCoeff5 hTables5
    (fun n hn => hLookup5 n (by omega)) (by decide +kernel))
