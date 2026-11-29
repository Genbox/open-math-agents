import OMAStatements.S_arxiv_2611_28382

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28382.main := by
  intro B _ M W hdet hM
  subst M
  simp [Matrix.det_fin_two, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] at hdet
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, show 2 * B = B * 2 by omega, pow_mul]
  linear_combination hdet