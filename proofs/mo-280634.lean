import OMAStatements.S_mo_280634
open OMA.S_mo_280634 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  simp [f, derivative_mul, derivative_pow, eval_mul, eval_add, eval_sub, eval_pow]
  <;> ring_nf <;> simp