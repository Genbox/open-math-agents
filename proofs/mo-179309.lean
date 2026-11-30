import OMAStatements.S_mo_179309
import Mathlib

open scoped BigOperators
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_179309.main := by
  refine ⟨?_, ?_⟩
  · intro n ε hε hε1
    have hn : (0:ℝ) < n + 1 := by positivity
    refine ⟨fun i => if i = 0 then 1 - ε else ε / (n + 1), ?_, ?_, ?_⟩
    · intro i; by_cases h : i = 0 <;> simp [h] <;> first | linarith | positivity
    · rw [Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_true, if_false]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_true, if_false]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      linarith
  · intro n err ε h
    rw [div_le_iff₀ (by positivity)]
    calc ∑ i, err i ≤ ∑ _i : Fin (n + 1), ε := sum_le_sum fun i _ => h i
      _ = ε * (n + 1 : ℝ) := by simp [mul_comm]
