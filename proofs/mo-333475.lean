import OMAStatements.S_mo_333475

theorem OMA.solution : type_of% @OMA.S_mo_333475.main := by
  intro a b h
  have hb : b = 0 := by
    by_contra hb
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hs : Real.sqrt 2 = ((-a / b : ℚ) : ℝ) := by
      push_cast
      apply (eq_div_iff hbR).2
      linarith
    exact irrational_sqrt_two ⟨-a / b, hs.symm⟩
  subst b
  constructor
  · have ha : (a : ℝ) = 0 := by simpa using h
    exact_mod_cast ha
  · rfl