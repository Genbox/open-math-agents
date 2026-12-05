import OMAStatements.S_mo_301361

open OMA.S_mo_301361

theorem OMA.solution : type_of% @OMA.S_mo_301361.main := by
  constructor
  · have h : (2 : Fin 3) ≠ 1 := by decide
    norm_num [boundary, Matrix.det_fin_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, h]
  · decide +kernel