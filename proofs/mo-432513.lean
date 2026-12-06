import OMAStatements.S_mo_432513

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  constructor
  · intro a b c d
    apply le_min
    · linarith [min_le_left a b, min_le_left c d]
    · linarith [min_le_right a b, min_le_right c d]
  · norm_num