import OMAStatements.S_mo_408619

open OMA.S_mo_408619

theorem OMA.solution : type_of% @OMA.S_mo_408619.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [A]
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [A] at *
  · intro i; fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_two, A]
  · norm_num [A, Matrix.det_fin_two]