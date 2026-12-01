import OMAStatements.S_mo_212946

theorem OMA.solution : type_of% @OMA.S_mo_212946.main := by
  constructor
  · simp [intervalIntegral.integral_const]
  · intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith [Real.pi_gt_three]