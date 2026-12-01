import OMAStatements.S_mo_194634

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  constructor
  · simpa [mul_comm, mul_left_comm, mul_assoc] using h.neg.exp.const_mul c
  · ring