import HardinBridge

open scoped BigOperators

def hMaskRow7 (a : Fin 128) : HRow 7 := fun j => a.val.testBit j.val

theorem hBound7 : ∀ r : HRow 7, hCode r < 128 := by decide +kernel

def hMaskIndex7 (r : HRow 7) : Fin 128 := ⟨hCode r, hBound7 r⟩

theorem hMaskLeft7 : ∀ a : Fin 128, hMaskIndex7 (hMaskRow7 a) = a := by decide +kernel

theorem hMaskRight7 : ∀ r : HRow 7, hMaskRow7 (hMaskIndex7 r) = r := by decide +kernel

def hMaskEquiv7 : Fin 128 ≃ HRow 7 where
  toFun := hMaskRow7
  invFun := hMaskIndex7
  left_inv := hMaskLeft7
  right_inv := hMaskRight7

theorem hMaskCode7 (a : Fin 128) : hCode (hMaskRow7 a) = a.val :=
  congrArg Fin.val (hMaskLeft7 a)

def hMaskOK7 (a : Fin 128) : Prop := a.val &&& (a.val >>> 1) = 0

def hMaskCompat7 (a b : Fin 128) : Prop :=
  a.val &&& (b.val ||| (b.val <<< 1) ||| (b.val >>> 1)) = 0

instance (a : Fin 128) : Decidable (hMaskOK7 a) := by unfold hMaskOK7; infer_instance
instance (a b : Fin 128) : Decidable (hMaskCompat7 a b) := by unfold hMaskCompat7; infer_instance

theorem hMaskOK_iff7 : ∀ a : Fin 128, hOK (hMaskRow7 a) ↔ hMaskOK7 a := by decide +kernel

theorem hTestOutside7 (a : Fin 128) (i : ℕ) (hi : 7 ≤ i) : a.val.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (by
    change 2^7 ≤ 2^i
    exact Nat.pow_le_pow_right (by decide) hi))

theorem hMaskCompat_iff7 (a b : Fin 128) : hCompat (hMaskRow7 a) (hMaskRow7 b) ↔ hMaskCompat7 a b := by
  constructor
  · intro h
    unfold hMaskCompat7
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.zero_testBit]
    by_cases hi : i < 7
    · cases ha : a.val.testBit i with
      | false => simp [ha]
      | true =>
        have hzero : b.val.testBit i = false := by
          have hh := h (⟨i,hi⟩ : Fin 7) (⟨i,hi⟩ : Fin 7) (by simp)
          simpa [hMaskRow7, ha] using hh
        have hprev : 1 ≤ i → b.val.testBit (i-1) = false := by
          intro hpos
          have hh := h (⟨i,hi⟩ : Fin 7) (⟨i-1,by omega⟩ : Fin 7) (by
            change Nat.dist i (i-1) ≤ 1
            rw [Nat.dist_eq_sub_of_le_right (by omega)]
            omega)
          simpa [hMaskRow7, ha] using hh
        have hnext : b.val.testBit (1+i) = false := by
          by_cases hlt : 1+i < 7
          · have hh := h (⟨i,hi⟩ : Fin 7) (⟨1+i,hlt⟩ : Fin 7) (by
              change Nat.dist i (1+i) ≤ 1
              rw [Nat.dist_eq_sub_of_le (by omega)]
              omega)
            simpa [hMaskRow7, ha] using hh
          · exact hTestOutside7 b (1+i) (by omega)
        simp [hzero,hnext]
        exact hprev
    · simp [hTestOutside7 a i (by omega)]
  · intro h i j hd ⟨ha,hb⟩
    change a.val.testBit i.val = true at ha
    change b.val.testBit j.val = true at hb
    have hh := congrArg (fun n : ℕ => n.testBit i.val) h
    change (a.val &&& (b.val ||| (b.val <<< 1) ||| (b.val >>> 1))).testBit i.val = _ at hh
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.zero_testBit, ha, Bool.true_and] at hh
    rcases lt_trichotomy i.val j.val with hlt|heq|hgt
    · rw [Nat.dist_eq_sub_of_le hlt.le] at hd
      have he : 1+i.val = j.val := by omega
      simp [he,hb] at hh
    · simp [heq,hb] at hh
    · rw [Nat.dist_eq_sub_of_le_right hgt.le] at hd
      have he : i.val-1 = j.val := by omega
      have hpos : i.val ≥ 1 := by omega
      simp [he,hb,hpos] at hh

def hFastStep7 (v : List ℤ) (a : Fin 128) : ℤ :=
  if hMaskOK7 a then ∑ b : Fin 128, if hMaskCompat7 a b then v.getD b.val 0 else 0 else 0

theorem hFastStep_eq7 (v : List ℤ) (a : Fin 128) :
    hStep (hTable v) (hMaskRow7 a) = hFastStep7 v a := by
  unfold hStep hFastStep7
  by_cases ha : hMaskOK7 a
  · have ha' := (hMaskOK_iff7 a).mpr ha
    simp only [ha, ha', ite_true]
    rw [← hMaskEquiv7.sum_comp (fun s => if hCompat (hMaskRow7 a) s then hTable v s else 0)]
    apply Finset.sum_congr rfl
    intro b _
    change (if hCompat (hMaskRow7 a) (hMaskRow7 b) then hTable v (hMaskRow7 b) else 0) = _
    simp only [hMaskCompat_iff7,hTable,hMaskCode7]
  · have ha' : ¬ hOK (hMaskRow7 a) := fun h => ha ((hMaskOK_iff7 a).mp h)
    simp [ha,ha']

theorem hFastCert7 (v w : List ℤ)
    (h : ∀ a : Fin 128, hFastStep7 v a = w.getD a.val 0) :
    hStep (hTable v : HRow 7 → ℤ) = hTable w := by
  funext r
  rw [← hMaskRight7 r, hFastStep_eq7, h]
  simp only [hTable,hMaskCode7]

def hFastTotal7 (v : List ℤ) : ℤ :=
  ∑ a : Fin 128, if a.val.testBit 0 = true then v.getD a.val 0 else 0

theorem hFastTotal_eq7 (v : List ℤ) : hTotal (hTable v : HRow 7 → ℤ) = hFastTotal7 v := by
  unfold hTotal hFastTotal7
  rw [← hMaskEquiv7.sum_comp (fun r => if r 0 = true then hTable v r else 0)]
  apply Finset.sum_congr rfl
  intro a _
  change (if hMaskRow7 a 0 = true then hTable v (hMaskRow7 a) else 0) = _
  rw [show hMaskRow7 a 0 = a.val.testBit 0 by rfl]
  simp only [hTable, hMaskCode7]
