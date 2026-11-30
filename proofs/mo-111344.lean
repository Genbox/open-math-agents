import OMAStatements.S_mo_111344

theorem OMA.solution : type_of% @OMA.S_mo_111344.main := by
  intro n A
  rw [Matrix.det_mul, Matrix.det_transpose]
  simp [pow_two]