import OMAStatements.S_mo_279514
import Mathlib

open OMA.S_mo_279514

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  constructor
  · simp only [F]
    ring
  constructor
  · simp only [F, mul_zero, zero_pow, zero_mul, add_zero, sub_zero]
    constructor <;> intro h <;> linear_combination h
  · have heq : (fun v : ℂ => F a v y 0) = fun v => 2*v-(3*y+1) := by
      funext v
      simp only [F, mul_zero, zero_pow, zero_mul, add_zero, sub_zero]
      ring
    rw [heq]
    have h := (((hasDerivAt_id x).const_mul (2 : ℂ)).sub_const (3*y+1)).deriv
    simpa using h