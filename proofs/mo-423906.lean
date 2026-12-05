import OMAStatements.S_mo_423906
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_423906.main := by
  intro n d X
  have h : (X.transpose * X).trace = ∑ j, ∑ i, (X i j)^2 := by
    simp [Matrix.trace, Matrix.mul_apply, pow_two]
  refine ⟨h, ?_⟩
  rw [h]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _