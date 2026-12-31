import Target
import HardinWidth1
import HardinWidth2
import HardinWidth3
import HardinWidth5
import HardinWidth6
import HardinWidth7

/- R. H. Hardin, OEIS A228506, empirical column recurrences.
   Related four-column row-decomposition method:
   https://github.com/the-omega-institute/trureturing/blob/294692ebaca5eda7b760081efcf0d87a2403b624/D5/S3/Combinatorics/TraceAvoidingArrays/HardinA228502Kings.lean
   The related work is Apache-2.0; the independent new vector and Hankel
   certificates here concern the other six columns. The repository provides
   the Apache-2.0 license text in docs/licenses/trureturing-Apache-2.0.txt.
-/

theorem wishpool_solution : wishpool_target_prop := by
  change
    (∀ n : ℕ, 3 ≤ n → hCount n 1 = hCount (n-1) 1 + hCount (n-2) 1) ∧
    (∀ n : ℕ, 3 ≤ n → hCount n 2 = hCount (n-1) 2 + 2 * hCount (n-2) 2) ∧
    (∀ n : ℕ, 4 ≤ n → hCount n 3 =
      2*hCount (n-1) 3 + 3*hCount (n-2) 3 - 2*hCount (n-3) 3) ∧
    (∀ n : ℕ, 7 ≤ n → hCount n 5 =
      2*hCount (n-1) 5 + 16*hCount (n-2) 5 + hCount (n-3) 5 -
      27*hCount (n-4) 5 + hCount (n-5) 5 + 4*hCount (n-6) 5) ∧
    ((∃ c : Fin 8 → ℤ, (∃ i : Fin 8, i.val+1 = 8 ∧ c i ≠ 0) ∧ hRec 6 8 c) ∧
      (∀ e : ℕ, 0 < e → e < 8 → ∀ c : Fin e → ℤ, ¬ hRec 6 e c)) ∧
    ((∃ c : Fin 14 → ℤ, (∃ i : Fin 14, i.val+1 = 14 ∧ c i ≠ 0) ∧ hRec 7 14 c) ∧
      (∀ e : ℕ, 0 < e → e < 14 → ∀ c : Fin e → ℤ, ¬ hRec 7 e c))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro n hn
    have h := hRec1 n (by omega)
    norm_num [hCoeff1, Fin.sum_univ_succ] at h
    omega
  · intro n hn
    have h := hRec2 n (by omega)
    norm_num [hCoeff2, Fin.sum_univ_succ] at h
    omega
  · intro n hn
    have h := hRec3 n (by omega)
    norm_num [hCoeff3, Fin.sum_univ_succ] at h
    omega
  · intro n hn
    have h := hRec5 n (by omega)
    norm_num [hCoeff5, Fin.sum_univ_succ] at h
    omega
  · exact ⟨⟨hCoeff6, ⟨⟨7, by decide⟩, by decide, by decide⟩, hRec6⟩, hShort6⟩
  · exact ⟨⟨hCoeff7, ⟨⟨13, by decide⟩, by decide, by decide⟩, hRec7⟩, hShort7⟩
