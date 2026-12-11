import Mathlib

def wishpool_target_prop : Prop :=
  let count : ℕ → ℕ → ℤ := fun n k =>
    ((Finset.univ.filter (fun A : Fin n × Fin k → Bool =>
      (∃ i : Fin n, ∃ j : Fin k, i.val = 0 ∧ j.val = 0 ∧ A (i, j) = true) ∧
      ∀ p q : Fin n × Fin k, p ≠ q →
        max (Nat.dist p.1.val q.1.val) (Nat.dist p.2.val q.2.val) = 1 →
        ¬ (A p = true ∧ A q = true))).card : ℤ)
  let satisfiesRecurrence : (k d : ℕ) → (Fin d → ℤ) → Prop := fun k d c =>
    ∀ n : ℕ, d < n →
      count n k = Finset.univ.sum (fun i : Fin d => c i * count (n - (i.val + 1)) k)
  let leastOrder : ℕ → ℕ → Prop := fun k d =>
    (∃ c : Fin d → ℤ,
      (∃ i : Fin d, i.val + 1 = d ∧ c i ≠ 0) ∧ satisfiesRecurrence k d c) ∧
    (∀ e : ℕ, 0 < e → e < d → ∀ c : Fin e → ℤ, ¬ satisfiesRecurrence k e c)
  (∀ n : ℕ, 3 ≤ n → count n 1 = count (n - 1) 1 + count (n - 2) 1) ∧
  (∀ n : ℕ, 3 ≤ n → count n 2 = count (n - 1) 2 + 2 * count (n - 2) 2) ∧
  (∀ n : ℕ, 4 ≤ n →
    count n 3 = 2 * count (n - 1) 3 + 3 * count (n - 2) 3 - 2 * count (n - 3) 3) ∧
  (∀ n : ℕ, 7 ≤ n →
    count n 5 = 2 * count (n - 1) 5 + 16 * count (n - 2) 5 + count (n - 3) 5 -
      27 * count (n - 4) 5 + count (n - 5) 5 + 4 * count (n - 6) 5) ∧
  leastOrder 6 8 ∧ leastOrder 7 14
