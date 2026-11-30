import OMAStatements.S_mo_140635

theorem OMA.solution : type_of% @OMA.S_mo_140635.main := by
  have h : Filter.Tendsto (fun n : ℕ => (2 : ℝ) * n + 1) Filter.atTop Filter.atTop := by
    exact Filter.tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  convert Real.tendsto_log_atTop.comp h using 1 <;> simp [Function.comp_def, pow_mul]