import HardinBridge

open scoped BigOperators

def hCoeff6 (i : Fin 8) : ℤ := ([3, 30, -17, -138, 85, 116, -42, -32] : List ℤ).getD i.val 0

def hT6_0 : List ℤ := [1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_0 : hVec 6 0 = hTable hT6_0 := by
  funext r
  exact (show ∀ r : HRow 6, hVec 6 0 r = hTable hT6_0 r from by decide +kernel) r

def hT6_1 : List ℤ := [21, 8, 5, 0, 6, 3, 0, 0, 6, 2, 2, 0, 0, 0, 0, 0, 5, 2, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 3, 2, 0, 2, 1, 0, 0, 3, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_1 : hVec 6 1 = hTable hT6_1 := by
  change hStep (hVec 6 0) = hTable hT6_1
  rw [hV6_0]
  funext r
  exact (show ∀ r : HRow 6, hStep (hTable hT6_0) r = hTable hT6_1 r from by decide +kernel) r

def hT6_2 : List ℤ := [85, 53, 43, 0, 47, 34, 0, 0, 47, 29, 29, 0, 0, 0, 0, 0, 43, 27, 21, 0, 29, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53, 33, 27, 0, 29, 21, 0, 0, 34, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_2 : hVec 6 2 = hTable hT6_2 := by
  change hStep (hVec 6 1) = hTable hT6_2
  rw [hV6_1]
  funext r
  exact (show ∀ r : HRow 6, hStep (hTable hT6_1) r = hTable hT6_2 r from by decide +kernel) r

def hT6_3 : List ℤ := [747, 367, 262, 0, 294, 181, 0, 0, 294, 138, 138, 0, 0, 0, 0, 0, 262, 132, 85, 0, 138, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 367, 179, 132, 0, 138, 85, 0, 0, 181, 85, 85, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_3 : hVec 6 3 = hTable hT6_3 := by
  change hStep (hVec 6 2) = hTable hT6_3
  rw [hV6_2]
  funext r
  exact (show ∀ r : HRow 6, hStep (hTable hT6_2) r = hTable hT6_3 r from by decide +kernel) r

def hT6_4 : List ℤ := [4375, 2421, 1851, 0, 2054, 1376, 0, 0, 2054, 1114, 1114, 0, 0, 0, 0, 0, 1851, 1041, 747, 0, 1114, 747, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2421, 1335, 1041, 0, 1114, 747, 0, 0, 1376, 747, 747, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_4 : hVec 6 4 = hTable hT6_4 := by
  change hStep (hVec 6 3) = hTable hT6_4
  rw [hV6_3]
  funext r
  exact (show ∀ r : HRow 6, hStep (hTable hT6_3) r = hTable hT6_4 r from by decide +kernel) r

def hT6_5 : List ℤ := [31387, 16359, 12077, 0, 13444, 8647, 0, 0, 13444, 6796, 6796, 0, 0, 0, 0, 0, 12077, 6429, 4375, 0, 6796, 4375, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16359, 8483, 6429, 0, 6796, 4375, 0, 0, 8647, 4375, 4375, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_5 : hVec 6 5 = hTable hT6_5 := by
  change hStep (hVec 6 4) = hTable hT6_5
  rw [hV6_4]
  funext r
  exact (show ∀ r : HRow 6, hStep (hTable hT6_4) r = hTable hT6_5 r from by decide +kernel) r

def hT6_6 : List ℤ := [202841, 108950, 81914, 0, 91094, 59823, 0, 0, 91094, 47746, 47746, 0, 0, 0, 0, 0, 81914, 44831, 31387, 0, 47746, 31387, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108950, 58275, 44831, 0, 47746, 31387, 0, 0, 59823, 31387, 31387, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_6 : hVec 6 6 = hTable hT6_6 := by
  change hStep (hVec 6 5) = hTable hT6_6
  rw [hV6_5]
  funext r
  exact (show ∀ r : HRow 6, hStep (hTable hT6_5) r = hTable hT6_6 r from by decide +kernel) r

def hT6_7 : List ℤ := [1382259, 731208, 544622, 0, 605761, 393705, 0, 0, 605761, 311791, 311791, 0, 0, 0, 0, 0, 544622, 293935, 202841, 0, 311791, 202841, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 731208, 385029, 293935, 0, 311791, 202841, 0, 0, 393705, 202841, 202841, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_7 : hVec 6 7 = hTable hT6_7 := by
  change hStep (hVec 6 6) = hTable hT6_7
  rw [hV6_6]
  funext r
  exact (show ∀ r : HRow 6, hStep (hTable hT6_6) r = hTable hT6_7 r from by decide +kernel) r

def hT6_8 : List ℤ := [9167119, 4886898, 3657555, 0, 4068261, 2658089, 0, 0, 4068261, 2113467, 2113467, 0, 0, 0, 0, 0, 3657555, 1988020, 1382259, 0, 2113467, 1382259, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4886898, 2593781, 1988020, 0, 2113467, 1382259, 0, 0, 2658089, 1382259, 1382259, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem hV6_8 : hVec 6 8 = hTable hT6_8 := by
  change hStep (hVec 6 7) = hTable hT6_8
  rw [hV6_7]
  funext r
  exact (show ∀ r : HRow 6, hStep (hTable hT6_7) r = hTable hT6_8 r from by decide +kernel) r

def hTables6 : List (List ℤ) := [hT6_0, hT6_1, hT6_2, hT6_3, hT6_4, hT6_5, hT6_6, hT6_7, hT6_8]
theorem hLookup6 (n : ℕ) (hn : n ≤ 8) : hVec 6 n = hTable (hTables6.getD n []) := by
  interval_cases n
  · exact hV6_0
  · exact hV6_1
  · exact hV6_2
  · exact hV6_3
  · exact hV6_4
  · exact hV6_5
  · exact hV6_6
  · exact hV6_7
  · exact hV6_8
theorem hRec6 : hRec 6 8 hCoeff6 :=
  hRec_ofCert 5 8 hCoeff6 (hCertifiedVector 6 8 hCoeff6 hTables6
    (fun n hn => hLookup6 n (by omega)) (by decide +kernel))

def hWeights6 (i : Fin 8) : ℤ := ([-786703598404752, -2575218809034080, 288607815170440, 3700800628925552, -195906021613032, -910326923412944, -65201043000520, 28880837537304] : List ℤ).getD i.val 0
def hValues6 : List ℤ := [8, 21, 239, 1252, 9528, 59839, 413786, 2724191, 18387032, 122539084, 821945828, 5495164996, 36800032261, 246231184011, 1648269251345]
theorem hC6_0 : hCount 1 6 = 8 := by
  rw [show 1 = 0+1 by rfl, hBridge, hV6_0]
  decide +kernel
theorem hC6_1 : hCount 2 6 = 21 := by
  rw [show 2 = 1+1 by rfl, hBridge, hV6_1]
  decide +kernel
theorem hC6_2 : hCount 3 6 = 239 := by
  rw [show 3 = 2+1 by rfl, hBridge, hV6_2]
  decide +kernel
theorem hC6_3 : hCount 4 6 = 1252 := by
  rw [show 4 = 3+1 by rfl, hBridge, hV6_3]
  decide +kernel
theorem hC6_4 : hCount 5 6 = 9528 := by
  rw [show 5 = 4+1 by rfl, hBridge, hV6_4]
  decide +kernel
theorem hC6_5 : hCount 6 6 = 59839 := by
  rw [show 6 = 5+1 by rfl, hBridge, hV6_5]
  decide +kernel
theorem hC6_6 : hCount 7 6 = 413786 := by
  rw [show 7 = 6+1 by rfl, hBridge, hV6_6]
  decide +kernel
theorem hC6_7 : hCount 8 6 = 2724191 := by
  rw [show 8 = 7+1 by rfl, hBridge, hV6_7]
  decide +kernel
theorem hC6_8 : hCount 9 6 = 18387032 := by
  rw [show 9 = 8+1 by rfl, hBridge, hV6_8]
  decide +kernel
theorem hC6_9 : hCount 10 6 = 122539084 := by
  have h := hRec6 10 (by decide)
  norm_num [hCoeff6, Fin.sum_univ_succ, hC6_0, hC6_1, hC6_2, hC6_3, hC6_4, hC6_5, hC6_6, hC6_7, hC6_8] at h
  exact h
theorem hC6_10 : hCount 11 6 = 821945828 := by
  have h := hRec6 11 (by decide)
  norm_num [hCoeff6, Fin.sum_univ_succ, hC6_0, hC6_1, hC6_2, hC6_3, hC6_4, hC6_5, hC6_6, hC6_7, hC6_8, hC6_9] at h
  exact h
theorem hC6_11 : hCount 12 6 = 5495164996 := by
  have h := hRec6 12 (by decide)
  norm_num [hCoeff6, Fin.sum_univ_succ, hC6_0, hC6_1, hC6_2, hC6_3, hC6_4, hC6_5, hC6_6, hC6_7, hC6_8, hC6_9, hC6_10] at h
  exact h
theorem hC6_12 : hCount 13 6 = 36800032261 := by
  have h := hRec6 13 (by decide)
  norm_num [hCoeff6, Fin.sum_univ_succ, hC6_0, hC6_1, hC6_2, hC6_3, hC6_4, hC6_5, hC6_6, hC6_7, hC6_8, hC6_9, hC6_10, hC6_11] at h
  exact h
theorem hC6_13 : hCount 14 6 = 246231184011 := by
  have h := hRec6 14 (by decide)
  norm_num [hCoeff6, Fin.sum_univ_succ, hC6_0, hC6_1, hC6_2, hC6_3, hC6_4, hC6_5, hC6_6, hC6_7, hC6_8, hC6_9, hC6_10, hC6_11, hC6_12] at h
  exact h
theorem hC6_14 : hCount 15 6 = 1648269251345 := by
  have h := hRec6 15 (by decide)
  norm_num [hCoeff6, Fin.sum_univ_succ, hC6_0, hC6_1, hC6_2, hC6_3, hC6_4, hC6_5, hC6_6, hC6_7, hC6_8, hC6_9, hC6_10, hC6_11, hC6_12, hC6_13] at h
  exact h
theorem hValuesProof6 (n : ℕ) (hn : n < 15) : hCount (n+1) 6 = hValues6.getD n 0 := by
  interval_cases n
  · exact hC6_0
  · exact hC6_1
  · exact hC6_2
  · exact hC6_3
  · exact hC6_4
  · exact hC6_5
  · exact hC6_6
  · exact hC6_7
  · exact hC6_8
  · exact hC6_9
  · exact hC6_10
  · exact hC6_11
  · exact hC6_12
  · exact hC6_13
  · exact hC6_14
theorem hShort6 : ∀ e : ℕ, 0 < e → e < 8 → ∀ c : Fin e → ℤ, ¬ hRec 6 e c :=
  hCertifiedShort 6 8 hWeights6 hValues6 (by exact hValuesProof6)
    (by decide +kernel) (by decide +kernel)
