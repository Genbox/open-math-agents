import OMAStatements.S_mo_231932

open OMA.S_mo_231932

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  have hq : 0 < 1-p := by linarith
  constructor
  · intro x hx hx1
    by_cases h : x < p
    · simp [enc, dec, h]
      constructor
      · positivity
      constructor
      · exact (div_lt_one hp).2 h
      · field_simp <;> ring
    · have hxge : p ≤ x := le_of_not_gt h
      simp [enc, dec, h]
      constructor
      · positivity
      constructor
      · apply (div_lt_one hq).2
        linarith
      · field_simp <;> ring
  · intro b u hu hu1
    cases b
    · have hge : p ≤ p+(1-p)*u := by nlinarith
      simp [dec, enc, not_lt.mpr hge]
      constructor
      · nlinarith
      constructor
      · nlinarith
      · field_simp <;> ring
    · have hlt : p*u < p := by nlinarith
      simp [dec, enc, hlt]
      constructor
      · positivity
      constructor
      · nlinarith
      · field_simp <;> ring