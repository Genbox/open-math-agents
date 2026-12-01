import OMAStatements.S_mo_237860

open OMA.S_mo_237860

theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  constructor <;> ext i j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    fin_cases i <;> fin_cases j <;> simp [skew, Matrix.one_apply, ha]