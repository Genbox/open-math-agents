import OMAStatements.S_mo_124612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  constructor
  · convert ((hasDerivAt_id t).const_mul (-b)).exp using 1 <;> try rfl
    all_goals simp only [id_eq]; ring
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp