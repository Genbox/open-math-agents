import OMAStatements.S_mo_362083

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    norm_num
  · rw [h]
    norm_num
    rw [← Real.exp_add]
    norm_num
    have hlt : Real.exp (-2) < 1 := by simpa using (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0))
    exact ne_of_gt hlt