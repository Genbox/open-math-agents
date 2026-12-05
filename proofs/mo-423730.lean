import OMAStatements.S_mo_423730
import Mathlib

open OMA.S_mo_423730

theorem OMA.solution : type_of% @OMA.S_mo_423730.main := by
  intro R inst D E c hcD hcE hcomm a b d
  simp only [bracket, Derivation.leibniz, map_sub, hcD, hcE, smul_eq_mul, mul_zero, add_zero]
  simp only [hcomm]
  ring