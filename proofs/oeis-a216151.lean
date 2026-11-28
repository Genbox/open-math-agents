import OMAStatements.S_oeis_a216151
import Mathlib

namespace OMA.S_oeis_a216151
open Finset

lemma a_succ (n : ℕ) :
    a (n + 3) = (∏ i ∈ range (n + 2), a (i + 1)) * ∑ i ∈ range (n + 2), a (i + 1) := by
  rw [a, Fin.prod_univ_eq_prod_range (fun i => a (i + 1)) (n + 2),
    Fin.sum_univ_eq_sum_range (fun i => a (i + 1)) (n + 2)]

lemma b_succ (n : ℕ) :
    b (n + 2) = (∏ i ∈ range (n + 1), b (i + 1)) * ∑ i ∈ range (n + 1), b (i + 1) := by
  rw [b, Fin.prod_univ_eq_prod_range (fun i => b (i + 1)) (n + 1),
    Fin.sum_univ_eq_sum_range (fun i => b (i + 1)) (n + 1)]

lemma b_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · simp [b]
    · rw [b_succ]
      apply Nat.mul_pos
      · apply Finset.prod_pos
        intro i hi
        exact ih (i + 1) (by have := Finset.mem_range.1 hi; omega) (by omega)
      · apply Finset.sum_pos
        · intro i hi
          exact ih (i + 1) (by have := Finset.mem_range.1 hi; omega) (by omega)
        · exact ⟨0, by simp⟩

lemma key : ∀ n : ℕ, ∀ m : ℕ, 1 ≤ m → m ≤ n → b m ≤ a m ∧ (2 ≤ m → b m < a m) := by
  intro n
  induction n with
  | zero => intro m h1 h2; omega
  | succ n ih =>
    intro m h1 h2
    by_cases hm : m ≤ n
    · exact ih m h1 hm
    · have hmn : m = n + 1 := by omega
      subst hmn
      rcases n with _ | _ | k
      · simp [a, b]
      · simp [a, b]
      · rw [a_succ, b_succ]
        have hle : ∀ i ∈ range (k + 2), b (i + 1) ≤ a (i + 1) := by
          intro i hi
          exact (ih (i + 1) (by omega) (by have := Finset.mem_range.1 hi; omega)).1
        have hP : ∏ i ∈ range (k + 2), b (i + 1) ≤ ∏ i ∈ range (k + 2), a (i + 1) :=
          Finset.prod_le_prod (fun i _ => Nat.zero_le _) hle
        have hPpos : 0 < ∏ i ∈ range (k + 2), b (i + 1) :=
          Finset.prod_pos (fun i hi => b_pos (i + 1) (by omega))
        have hS : ∑ i ∈ range (k + 2), b (i + 1) < ∑ i ∈ range (k + 2), a (i + 1) := by
          apply Finset.sum_lt_sum hle
          refine ⟨1, by simp, ?_⟩
          exact (ih 2 (by omega) (by omega)).2 (le_refl 2)
        have hPa : 0 < ∏ i ∈ range (k + 2), a (i + 1) := lt_of_lt_of_le hPpos hP
        refine ⟨?_, fun _ => ?_⟩
        · exact Nat.mul_le_mul hP hS.le
        · calc (∏ i ∈ range (k + 2), b (i + 1)) * ∑ i ∈ range (k + 2), b (i + 1)
              ≤ (∏ i ∈ range (k + 2), a (i + 1)) * ∑ i ∈ range (k + 2), b (i + 1) :=
                Nat.mul_le_mul_right _ hP
            _ < (∏ i ∈ range (k + 2), a (i + 1)) * ∑ i ∈ range (k + 2), a (i + 1) :=
                Nat.mul_lt_mul_of_pos_left hS hPa

end OMA.S_oeis_a216151

theorem OMA.solution : type_of% @OMA.S_oeis_a216151.main := by
  intro n hn
  exact (OMA.S_oeis_a216151.key n n (by omega) le_rfl).2 hn
