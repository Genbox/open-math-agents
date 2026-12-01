import OMAStatements.S_mo_234187

theorem OMA.solution : type_of% @OMA.S_mo_234187.main := by
  constructor
  · intro a b c d h
    nlinarith [sq_nonneg (a-d), sq_nonneg (b+c)]
  · norm_num