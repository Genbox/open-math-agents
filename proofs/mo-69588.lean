import OMAStatements.S_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have ha : Real.arctan x < 0 := Real.arctan_lt_zero.mpr hx
      have hm : 0 ≤ J*Real.arctan x := mul_nonneg_of_nonpos_of_nonpos hJ (le_of_lt ha)
      linarith
    · exact hx
    · have ha : 0 < Real.arctan x := Real.arctan_pos.mpr hx
      have hm : J*Real.arctan x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hJ (le_of_lt ha)
      linarith
  · rintro rfl
    simp