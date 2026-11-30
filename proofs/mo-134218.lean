import OMAStatements.S_mo_134218

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨?_, continuous_abs, not_differentiableAt_abs_zero⟩
  intro x
  have h : 1 ≤ Real.exp |x| := by
    linarith [Real.add_one_le_exp |x|, abs_nonneg x]
  have hp := mul_nonneg (sub_nonneg.mpr h) (abs_nonneg x)
  simpa using (show |x| ≤ Real.exp |x| * |x| by nlinarith [hp])