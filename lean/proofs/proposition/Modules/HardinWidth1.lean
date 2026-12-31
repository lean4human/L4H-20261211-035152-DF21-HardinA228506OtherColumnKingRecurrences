import HardinBridge

open scoped BigOperators

def hCoeff1 (i : Fin 2) : ℤ := ([1, 1] : List ℤ).getD i.val 0

def hT1_0 : List ℤ := [1, 1]
theorem hV1_0 : hVec 1 0 = hTable hT1_0 := by
  funext r
  exact (show ∀ r : HRow 1, hVec 1 0 r = hTable hT1_0 r from by decide +kernel) r

def hT1_1 : List ℤ := [2, 1]
theorem hV1_1 : hVec 1 1 = hTable hT1_1 := by
  change hStep (hVec 1 0) = hTable hT1_1
  rw [hV1_0]
  funext r
  exact (show ∀ r : HRow 1, hStep (hTable hT1_0) r = hTable hT1_1 r from by decide +kernel) r

def hT1_2 : List ℤ := [3, 2]
theorem hV1_2 : hVec 1 2 = hTable hT1_2 := by
  change hStep (hVec 1 1) = hTable hT1_2
  rw [hV1_1]
  funext r
  exact (show ∀ r : HRow 1, hStep (hTable hT1_1) r = hTable hT1_2 r from by decide +kernel) r

def hTables1 : List (List ℤ) := [hT1_0, hT1_1, hT1_2]
theorem hLookup1 (n : ℕ) (hn : n ≤ 2) : hVec 1 n = hTable (hTables1.getD n []) := by
  interval_cases n
  · exact hV1_0
  · exact hV1_1
  · exact hV1_2
theorem hRec1 : hRec 1 2 hCoeff1 :=
  hRec_ofCert 0 2 hCoeff1 (hCertifiedVector 1 2 hCoeff1 hTables1
    (fun n hn => hLookup1 n (by omega)) (by decide +kernel))
