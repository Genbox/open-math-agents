import OMAStatements.S_mo_228295

theorem OMA.solution : type_of% @OMA.S_mo_228295.main := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    rw [ih]
    nlinarith