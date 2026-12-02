import OMAStatements.S_mo_279679
import Mathlib

open OMA.S_mo_279679
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E inst1 inst2 x c g r s hx hc
  apply le_min
  · exact (real_inner_le_norm x g).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg g))
  · have h := (real_inner_le_norm (x-c) g).trans
      (mul_le_mul_of_nonneg_right hc (norm_nonneg g))
    rw [inner_sub_left] at h
    linarith