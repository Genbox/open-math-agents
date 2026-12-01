import OMAStatements.S_mo_234334

theorem OMA.solution : type_of% @OMA.S_mo_234334.main := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num only [show (2 : ℝ)*3 = 6 by norm_num]
  have h₁ := Real.sqrt_nonneg (6 : ℝ)
  have h₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  nlinarith