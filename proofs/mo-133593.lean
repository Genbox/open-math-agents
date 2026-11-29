import OMAStatements.S_mo_133593
import Mathlib

open Polynomial

namespace OMA.S_mo_133593

private lemma st : Nat.stirlingSecond 7 1 = 1 ∧ Nat.stirlingSecond 7 2 = 63 ∧ Nat.stirlingSecond 7 3 = 301
    ∧ Nat.stirlingSecond 7 4 = 350 ∧ Nat.stirlingSecond 7 5 = 140 ∧ Nat.stirlingSecond 7 6 = 21 := by
  decide +kernel

end OMA.S_mo_133593

theorem OMA.solution : type_of% @OMA.S_mo_133593.main := by
  intro A h0 h1 hr
  have e : ∀ n, 2 ≤ n → A n = ∑ k ∈ Finset.range n, C ((Nat.stirlingSecond n k : ℕ) : ℤ) * A k * X := hr
  have a2 : A 2 = X := by
    rw [e 2 (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1, Nat.stirlingSecond]
  have a3 : A 3 = X + C 3 * X ^ 2 := by
    rw [e 3 (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1, a2, Nat.stirlingSecond]
    ring_nf
  have a4 : A 4 = X + C 13 * X ^ 2 + C 18 * X ^ 3 := by
    rw [e 4 (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1, a2, a3, Nat.stirlingSecond]
    ring_nf
  have a5 : A 5 = X + C 50 * X ^ 2 + C 205 * X ^ 3 + C 180 * X ^ 4 := by
    rw [e 5 (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1, a2, a3, a4, Nat.stirlingSecond]
    ring_nf
  have a6 : A 6 = X + C 201 * X ^ 2 + C 1865 * X ^ 3 + C 4245 * X ^ 4 + C 2700 * X ^ 5 := by
    rw [e 6 (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1, a2, a3, a4, a5, Nat.stirlingSecond]
    ring_nf
  have a7 : A 7 = X + C 875 * X ^ 2 + C 16674 * X ^ 3 + C 74165 * X ^ 4 + C 114345 * X ^ 5
      + C 56700 * X ^ 6 := by
    rw [e 7 (by norm_num)]
    simp [Finset.sum_range_succ, h0, h1, a2, a3, a4, a5, a6, Nat.stirlingSecond]
    ring_nf
  refine ⟨a2, a3, a4, a5, a6, ?_, ?_, ?_⟩ <;> rw [a7] <;> simp [coeff_X, coeff_C_mul, coeff_X_pow]
