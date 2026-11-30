import OMAStatements.S_mo_140820

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hsmall
  have hw := Matrix.add_mul_mul_inv_eq_sub A U 1 U.transpose hA isUnit_one (by simpa [Matrix.mul_assoc] using hsmall)
  simpa [Matrix.mul_assoc] using hw