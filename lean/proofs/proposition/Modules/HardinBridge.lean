import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

open scoped BigOperators

abbrev HRow (k : ℕ) := Fin k → Bool

def hOK {k : ℕ} (x : HRow k) : Prop :=
  ∀ i j : Fin k, Nat.dist i.val j.val = 1 → ¬ (x i = true ∧ x j = true)

def hCompat {k : ℕ} (x y : HRow k) : Prop :=
  ∀ i j : Fin k, Nat.dist i.val j.val ≤ 1 → ¬ (x i = true ∧ y j = true)

instance {k : ℕ} (x : HRow k) : Decidable (hOK x) := by unfold hOK; infer_instance
instance {k : ℕ} (x y : HRow k) : Decidable (hCompat x y) := by unfold hCompat; infer_instance

def hGood {n k : ℕ} (A : Fin n → HRow k) : Prop :=
  (∀ i, hOK (A i)) ∧
    ∀ i j : Fin n, i.val + 1 = j.val → hCompat (A i) (A j)

instance {n k : ℕ} (A : Fin n → HRow k) : Decidable (hGood A) := by unfold hGood; infer_instance

theorem hGood_iff {n k : ℕ} (A : Fin n → HRow k) :
    hGood A ↔
      ∀ p q : Fin n × Fin k, p ≠ q →
        max (Nat.dist p.1.val q.1.val) (Nat.dist p.2.val q.2.val) = 1 →
        ¬ (A p.1 p.2 = true ∧ A q.1 q.2 = true) := by
  constructor
  · intro ⟨hr,hc⟩ ⟨i,a⟩ ⟨j,b⟩ hne hd
    have hij : Nat.dist i.val j.val ≤ 1 := le_trans (le_max_left _ _) hd.le
    have hab : Nat.dist a.val b.val ≤ 1 := le_trans (le_max_right _ _) hd.le
    rcases lt_trichotomy i.val j.val with h|h|h
    · apply hc i j (by rw [Nat.dist_eq_sub_of_le h.le] at hij; omega) a b hab
    · have he : i = j := Fin.ext h
      subst j
      have hab' : Nat.dist a.val b.val = 1 := by simpa using hd
      exact hr i a b hab'
    · have hab' : Nat.dist b.val a.val ≤ 1 := by simpa [Nat.dist_comm] using hab
      intro hboth
      exact hc j i (by rw [Nat.dist_eq_sub_of_le_right h.le] at hij; omega) b a hab' ⟨hboth.2,hboth.1⟩
  · intro h
    constructor
    · intro i a b hab
      apply h (i,a) (i,b)
      · intro e
        have : a = b := congrArg Prod.snd e
        subst b
        simp at hab
      · simp [hab]
    · intro i j hij a b hab
      apply h (i,a) (j,b)
      · intro e
        have : i = j := congrArg Prod.fst e
        subst j
        omega
      · have : Nat.dist i.val j.val = 1 := by rw [Nat.dist_eq_sub_of_le (by omega)]; omega
        simp [this, max_eq_left hab]

theorem hGood_cons {n k : ℕ} (x : HRow k) (A : Fin n → HRow k) :
    hGood (Fin.cons x A) ↔ hOK x ∧ hGood A ∧
      ∀ j : Fin n, j.val = 0 → hCompat x (A j) := by
  constructor
  · intro ⟨hr,hc⟩
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · simpa using hr 0
    · intro i
      simpa using hr i.succ
    · intro i j hij
      simpa using hc i.succ j.succ (by simpa using congrArg Nat.succ hij)
    · intro j hj
      simpa using hc 0 j.succ (by simpa using hj)
  · rintro ⟨hx,⟨hr,hc⟩,hfirst⟩
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using hr j
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp
        · intro hh
          simpa using hfirst j' (by simpa using hh.symm)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp
        · intro hh
          simpa using hc i' j' (by simpa using hh)


def hStep {k : ℕ} (w : HRow k → ℤ) (r : HRow k) : ℤ :=
  if hOK r then ∑ s : HRow k, if hCompat r s then w s else 0 else 0

def hVec (k : ℕ) : ℕ → HRow k → ℤ
  | 0, r => if hOK r then 1 else 0
  | n + 1, r => hStep (hVec k n) r

def hBoardCount (k n : ℕ) (r : HRow k) : ℤ :=
  ∑ f : Fin n → HRow k, if hGood (Fin.cons r f) then 1 else 0

theorem hConsNext {n k : ℕ} (r s : HRow k) (f : Fin n → HRow k) :
    hGood (Fin.cons r (Fin.cons s f)) ↔ hOK r ∧ hGood (Fin.cons s f) ∧ hCompat r s := by
  rw [hGood_cons]
  constructor
  · rintro ⟨hr,hf,hc⟩
    exact ⟨hr,hf,hc 0 rfl⟩
  · rintro ⟨hr,hf,hc⟩
    refine ⟨hr,hf,?_⟩
    intro j hj
    have hj' : j = 0 := Fin.ext hj
    subst j
    exact hc

theorem hBoardCount_eq (k n : ℕ) : hBoardCount k n = hVec k n := by
  induction n with
  | zero =>
    funext r
    simp [hBoardCount,hVec,hGood]
  | succ n ih =>
    funext r
    unfold hBoardCount
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => HRow k)).sum_comp
      (fun f => if hGood (Fin.cons r f) then (1 : ℤ) else 0), Fintype.sum_prod_type]
    change (∑ s : HRow k, ∑ f : Fin n → HRow k,
      if hGood (Fin.cons r (Fin.cons s f)) then (1 : ℤ) else 0) = hStep (hVec k n) r
    rw [← ih]
    unfold hStep hBoardCount
    by_cases hr : hOK r
    · simp only [hr, ite_true]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hc : hCompat r s <;> simp [hConsNext, hr, hc]
    · simp [hConsNext,hr]

def hCount (n k : ℕ) : ℤ :=
  ((Finset.univ.filter (fun A : Fin n × Fin k → Bool =>
      (∃ i : Fin n, ∃ j : Fin k, i.val = 0 ∧ j.val = 0 ∧ A (i, j) = true) ∧
      ∀ p q : Fin n × Fin k, p ≠ q →
        max (Nat.dist p.1.val q.1.val) (Nat.dist p.2.val q.2.val) = 1 →
        ¬ (A p = true ∧ A q = true))).card : ℤ)

def hTotal {k : ℕ} (w : HRow (k+1) → ℤ) : ℤ :=
  ∑ r : HRow (k+1), if r 0 = true then w r else 0

theorem hBridge (n k : ℕ) : hCount (n+1) (k+1) = hTotal (hVec (k+1) n) := by
  let e := Equiv.curry (Fin (n+1)) (Fin (k+1)) Bool
  have hc : hCount (n+1) (k+1) =
      ∑ f : Fin (n+1) → HRow (k+1), if f 0 0 = true ∧ hGood f then 1 else 0 := by
    rw [hCount, Finset.natCast_card_filter]
    rw [← e.sum_comp (fun f => if f 0 0 = true ∧ hGood f then (1 : ℤ) else 0)]
    apply Finset.sum_congr rfl
    intro A _
    simp only [e, Equiv.curry_apply, Function.curry]
    have hcorner : (∃ i : Fin (n+1), ∃ j : Fin (k+1),
        i.val = 0 ∧ j.val = 0 ∧ A (i,j) = true) ↔ A (0,0) = true := by
      constructor
      · rintro ⟨i,j,hi,hj,h⟩
        have hi' : i = 0 := Fin.ext hi
        have hj' : j = 0 := Fin.ext hj
        simpa [hi',hj'] using h
      · intro h
        exact ⟨0,0,rfl,rfl,h⟩
    simp only [hcorner,hGood_iff]; rfl
  rw [hc]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => HRow (k+1))).sum_comp
    (fun f => if f 0 0 = true ∧ hGood f then (1 : ℤ) else 0), Fintype.sum_prod_type]
  change (∑ r : HRow (k+1), ∑ f : Fin n → HRow (k+1),
    if r 0 = true ∧ hGood (Fin.cons r f) then (1 : ℤ) else 0) = _
  unfold hTotal
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r 0 = true
  · simp only [hr, true_and, ite_true]
    exact congrFun (hBoardCount_eq (k+1) n) r
  · simp [hr]

def hStepLinear (k : ℕ) : (HRow k → ℤ) →ₗ[ℤ] (HRow k → ℤ) where
  toFun := hStep
  map_add' := by
    intro a b
    funext r
    unfold hStep
    by_cases hr : hOK r
    · simp only [hr, ite_true, Pi.add_apply, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hc : hCompat r s <;> simp [hc]
    · simp [hr]
  map_smul' := by
    intro z a
    funext r
    unfold hStep
    by_cases hr : hOK r
    · simp only [hr, ite_true, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hc : hCompat r s <;> simp [hc]
    · simp [hr]

def hTotalLinear (k : ℕ) : (HRow (k+1) → ℤ) →ₗ[ℤ] ℤ where
  toFun := hTotal
  map_add' := by
    intro a b
    unfold hTotal
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s 0 = true <;> simp [h]
  map_smul' := by
    intro z a
    unfold hTotal
    simp only [smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s 0 = true <;> simp [h]

theorem hPropagate (k d : ℕ) (c : Fin d → ℤ)
    (hc : hVec k d = ∑ i : Fin d, c i • hVec k (d - (i.val+1))) :
    ∀ t : ℕ, hVec k (t+d) = ∑ i : Fin d, c i • hVec k (t+(d-(i.val+1))) := by
  intro t
  induction t with
  | zero => simpa using hc
  | succ t ih =>
    have hs : t + 1 + d = (t+d)+1 := by omega
    rw [hs]
    change hStepLinear k (hVec k (t+d)) = _
    rw [ih,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    congr 1
    have he : t + 1 + (d - (i.val + 1)) = (t+(d-(i.val+1)))+1 := by omega
    rw [he]
    rfl

def hRec (k d : ℕ) (c : Fin d → ℤ) : Prop :=
  ∀ n : ℕ, d < n →
    hCount n k = ∑ i : Fin d, c i * hCount (n-(i.val+1)) k

theorem hRec_ofCert (k d : ℕ) (c : Fin d → ℤ)
    (hc : hVec (k+1) d = ∑ i : Fin d, c i • hVec (k+1) (d-(i.val+1))) :
    hRec (k+1) d c := by
  intro n hn
  obtain ⟨t, ht⟩ : ∃ t : ℕ, n = t+d+1 := ⟨n-d-1, by omega⟩
  subst n
  rw [hBridge]
  change hTotalLinear k (hVec (k+1) (t+d)) = _
  rw [hPropagate _ _ _ hc, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change c i * hTotal (hVec (k+1) (t+(d-(i.val+1)))) = _
  have he : t+d+1 - (i.val+1) = t+(d-(i.val+1))+1 := by have := i.isLt; omega
  rw [he,hBridge]

theorem hNoShort (k d : ℕ) (w : Fin d → ℤ)
    (hz : ∀ j : ℕ, j+1 < d → ∑ i : Fin d, w i * hCount (i.val+j+1) k = 0)
    (hnz : (∑ i : Fin d, w i * hCount (i.val+d) k) ≠ 0) :
    ∀ e : ℕ, 0 < e → e < d → ∀ c : Fin e → ℤ, ¬ hRec k e c := by
  intro e he hed c hrec
  apply hnz
  calc
    ∑ i : Fin d, w i * hCount (i.val+d) k =
        ∑ i : Fin d, w i * (∑ j : Fin e, c j * hCount (i.val+d-(j.val+1)) k) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hrec (i.val+d) (by omega)]
    _ = ∑ j : Fin e, c j * (∑ i : Fin d, w i * hCount (i.val+(d-(j.val+1)-1)+1) k) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          have hh : i.val+d-(j.val+1) = i.val+(d-(j.val+1)-1)+1 := by have := j.isLt; omega
          rw [hh]
          ring
    _ = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [hz _ (by have := j.isLt; omega),mul_zero]

def hCode {k : ℕ} (r : HRow k) : ℕ := ∑ j : Fin k, if r j then 2^j.val else 0

def hTable {k : ℕ} (v : List ℤ) (r : HRow k) : ℤ := v.getD (hCode r) 0

theorem hCertifiedVector (k d : ℕ) (c : Fin d → ℤ) (tab : List (List ℤ))
    (hv : ∀ n : ℕ, n ≤ d → hVec k n = hTable (tab.getD n []))
    (hc : ∀ r : HRow k, hTable (tab.getD d []) r =
      ∑ i : Fin d, c i * hTable (tab.getD (d-(i.val+1)) []) r) :
    hVec k d = ∑ i : Fin d, c i • hVec k (d-(i.val+1)) := by
  funext r
  rw [hv d le_rfl]
  rw [hc]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv _ (by omega)]

theorem hCertifiedShort (k d : ℕ) (w : Fin d → ℤ) (values : List ℤ)
    (hv : ∀ n : ℕ, n < 2*d-1 → hCount (n+1) k = values.getD n 0)
    (hz : ∀ j : Fin (d-1), ∑ i : Fin d, w i * values.getD (i.val+j.val) 0 = 0)
    (hnz : (∑ i : Fin d, w i * values.getD (i.val+d-1) 0) ≠ 0) :
    ∀ e : ℕ, 0 < e → e < d → ∀ c : Fin e → ℤ, ¬ hRec k e c := by
  apply hNoShort k d w
  · intro j hj
    rw [← hz ⟨j,by omega⟩]
    apply Finset.sum_congr rfl
    intro i _
    rw [hv _ (by have := i.isLt; omega)]
  · rw [show (∑ i : Fin d, w i * hCount (i.val+d) k) =
        ∑ i : Fin d, w i * values.getD (i.val+d-1) 0 from by
        apply Finset.sum_congr rfl
        intro i _
        have hd : 0 < d := by have := i.isLt; omega
        rw [show i.val+d = (i.val+d-1)+1 by omega, hv _ (by have := i.isLt; omega)]
        simp]
    exact hnz
