import OMAStatements.S_mo_222250

theorem OMA.solution : type_of% @OMA.S_mo_222250.main := by
  constructor
  · intro n hn hN
    interval_cases n <;> norm_num
  · norm_num