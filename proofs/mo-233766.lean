import OMAStatements.S_mo_233766

theorem OMA.solution : type_of% @OMA.S_mo_233766.main := by
  constructor
  · intro z hz
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  · norm_num