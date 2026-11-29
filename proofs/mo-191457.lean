import OMAStatements.S_mo_191457

theorem OMA.solution : type_of% @OMA.S_mo_191457.main := by
  constructor
  · ring
  constructor
  · norm_num [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one]
  · intro q
    nlinarith [sq_nonneg (q - 1 / 2)]