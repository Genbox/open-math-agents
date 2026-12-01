import OMAStatements.S_mo_236328

theorem OMA.solution : type_of% @OMA.S_mo_236328.main := by
  intro d x y
  simpa [mul_comm, mul_left_comm, mul_assoc] using (add_pow (x^2) (y^2) d).symm