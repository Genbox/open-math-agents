import OMAStatements.S_mo_260058

theorem OMA.solution : type_of% @OMA.S_mo_260058.main := by
  intro n k B u v
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring