import OMAStatements.S_mo_235777

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  constructor
  · norm_num [pow_succ, Complex.I_sq]
  · simp [Polynomial.bernoulli_one]