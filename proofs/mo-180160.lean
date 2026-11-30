import OMAStatements.S_mo_180160

 theorem OMA.solution : type_of% @OMA.S_mo_180160.main := by
  intro Ω _ μ _ X m c i hm hc hX hi hmean
  have hp : 0 < m^i := pow_pos hm _
  have h := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hX hi (c * m^i)
  rw [hmean] at h
  apply (le_div_iff₀ hc).2
  have hh : m^i * (μ.real {ω | c * m^i ≤ X ω} * c) ≤ m^i * 1 := by
    nlinarith [h]
  exact (mul_le_mul_iff_right₀ hp).mp hh