import OMAStatements.S_mo_130207
import Mathlib

open OMA.S_mo_130207

theorem OMA.solution : type_of% @OMA.S_mo_130207.main := by
  intro ι s x
  simpa [← pow_mul] using (Finset.sum_sq_le_sq_sum_of_nonneg
    (s := s) (f := fun i => (x i)^2) (fun i _ => sq_nonneg (x i)))