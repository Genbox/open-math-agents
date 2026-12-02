import OMAStatements.S_mo_307230
import Mathlib

open OMA.S_mo_307230
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_307230.main := by
  intro H inst1 inst2 K inst3 u F hu v hv
  have hz := K.starProjection_inner_eq_zero u v hv
  rw [inner_sub_left] at hz
  linarith [hu v hv]