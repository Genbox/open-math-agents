import OMAStatements.S_mo_162982

theorem OMA.solution : type_of% @OMA.S_mo_162982.main := by
  intro m b a c x δ hax hxc
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr hax.ne'
  have hcx : c - x ≠ 0 := sub_ne_zero.mpr hxc.ne'
  constructor
  · ring
  constructor
  · intro y
    simp
  constructor
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (by continuity) (by continuity)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (by continuity) (by continuity)]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring