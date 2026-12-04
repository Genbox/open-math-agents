import OMAStatements.S_mo_202012

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have he : (Real.log 3 / Real.log 2) * (1 + K / Real.log 2) =
      (Real.log 3 * (Real.log 2 + K)) / (Real.log 2)^2 := by field_simp
  rw [he] at h
  have hh : 2*(Real.log 2)^2 < Real.log 3 * (Real.log 2 + K) :=
    (lt_div_iff₀ (sq_pos_of_pos h2)).mp h
  have hh' : 2*(Real.log 2)^2 / Real.log 3 < Real.log 2 + K :=
    (div_lt_iff₀ h3).2 (by nlinarith)
  linarith