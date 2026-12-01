import OMAStatements.S_mo_230929

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_230929.main := by
  intro R inst f
  simp [Polynomial.derivative_add, Polynomial.derivative_mul]
  ring