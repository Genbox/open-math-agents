import OMAStatements.S_mo_141191

theorem OMA.solution : type_of% @OMA.S_mo_141191.main := by
  have hp := Real.pi_gt_three
  have h : (2:ℝ)/Real.pi < 1 := by
    apply (div_lt_one (by positivity : 0 < Real.pi)).2
    linarith
  have hs := Real.sqrt_lt_sqrt (by positivity : 0 ≤ (2:ℝ)/Real.pi) h
  simpa using hs