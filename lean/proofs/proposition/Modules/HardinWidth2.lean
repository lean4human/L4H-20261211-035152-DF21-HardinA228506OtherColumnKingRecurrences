import HardinBridge

open scoped BigOperators

def hCoeff2 (i : Fin 2) : ℤ := ([1, 2] : List ℤ).getD i.val 0

def hT2_0 : List ℤ := [1, 1, 1, 0]
theorem hV2_0 : hVec 2 0 = hTable hT2_0 := by
  funext r
  exact (show ∀ r : HRow 2, hVec 2 0 r = hTable hT2_0 r from by decide +kernel) r

def hT2_1 : List ℤ := [3, 1, 1, 0]
theorem hV2_1 : hVec 2 1 = hTable hT2_1 := by
  change hStep (hVec 2 0) = hTable hT2_1
  rw [hV2_0]
  funext r
  exact (show ∀ r : HRow 2, hStep (hTable hT2_0) r = hTable hT2_1 r from by decide +kernel) r

def hT2_2 : List ℤ := [5, 3, 3, 0]
theorem hV2_2 : hVec 2 2 = hTable hT2_2 := by
  change hStep (hVec 2 1) = hTable hT2_2
  rw [hV2_1]
  funext r
  exact (show ∀ r : HRow 2, hStep (hTable hT2_1) r = hTable hT2_2 r from by decide +kernel) r

def hTables2 : List (List ℤ) := [hT2_0, hT2_1, hT2_2]
theorem hLookup2 (n : ℕ) (hn : n ≤ 2) : hVec 2 n = hTable (hTables2.getD n []) := by
  interval_cases n
  · exact hV2_0
  · exact hV2_1
  · exact hV2_2
theorem hRec2 : hRec 2 2 hCoeff2 :=
  hRec_ofCert 1 2 hCoeff2 (hCertifiedVector 2 2 hCoeff2 hTables2
    (fun n hn => hLookup2 n (by omega)) (by decide +kernel))
