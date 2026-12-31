import HardinBridge

open scoped BigOperators

def hCoeff3 (i : Fin 3) : ℤ := ([2, 3, -2] : List ℤ).getD i.val 0

def hT3_0 : List ℤ := [1, 1, 1, 0, 1, 1, 0, 0]
theorem hV3_0 : hVec 3 0 = hTable hT3_0 := by
  funext r
  exact (show ∀ r : HRow 3, hVec 3 0 r = hTable hT3_0 r from by decide +kernel) r

def hT3_1 : List ℤ := [5, 2, 1, 0, 2, 1, 0, 0]
theorem hV3_1 : hVec 3 1 = hTable hT3_1 := by
  change hStep (hVec 3 0) = hTable hT3_1
  rw [hV3_0]
  funext r
  exact (show ∀ r : HRow 3, hStep (hTable hT3_0) r = hTable hT3_1 r from by decide +kernel) r

def hT3_2 : List ℤ := [11, 7, 5, 0, 7, 5, 0, 0]
theorem hV3_2 : hVec 3 2 = hTable hT3_2 := by
  change hStep (hVec 3 1) = hTable hT3_2
  rw [hV3_1]
  funext r
  exact (show ∀ r : HRow 3, hStep (hTable hT3_1) r = hTable hT3_2 r from by decide +kernel) r

def hT3_3 : List ℤ := [35, 18, 11, 0, 18, 11, 0, 0]
theorem hV3_3 : hVec 3 3 = hTable hT3_3 := by
  change hStep (hVec 3 2) = hTable hT3_3
  rw [hV3_2]
  funext r
  exact (show ∀ r : HRow 3, hStep (hTable hT3_2) r = hTable hT3_3 r from by decide +kernel) r

def hTables3 : List (List ℤ) := [hT3_0, hT3_1, hT3_2, hT3_3]
theorem hLookup3 (n : ℕ) (hn : n ≤ 3) : hVec 3 n = hTable (hTables3.getD n []) := by
  interval_cases n
  · exact hV3_0
  · exact hV3_1
  · exact hV3_2
  · exact hV3_3
theorem hRec3 : hRec 3 3 hCoeff3 :=
  hRec_ofCert 2 3 hCoeff3 (hCertifiedVector 3 3 hCoeff3 hTables3
    (fun n hn => hLookup3 n (by omega)) (by decide +kernel))
