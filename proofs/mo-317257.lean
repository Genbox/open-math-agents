import OMAStatements.S_mo_317257

open OMA.S_mo_317257

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  constructor
  · ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> norm_num [L, Λ, H, Fin.sum_univ_two]
  constructor
  · ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> norm_num [L, Λ, H, Fin.sum_univ_two]
  · ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> norm_num [L, Λ, H, Fin.sum_univ_two]