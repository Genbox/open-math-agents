import OMAStatements.S_mo_330312

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R instR instS u h hu j
  have hdiag := congrArg (fun m : Matrix (Fin n) (Fin n) R => m j j) hu
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  simpa only [(h _ _).1, (h _ _).2] using hdiag