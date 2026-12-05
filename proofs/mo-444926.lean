import OMAStatements.S_mo_444926

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hq : (n : ℚ)^2 = (q : ℚ)^2 := by
    by_contra hne
    have hb : ((n : ℝ)^2 - (q : ℝ)^2) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr hne
    have heq : alpha = (((p : ℚ)^2 - (m : ℚ)^2) / ((n : ℚ)^2 - (q : ℚ)^2) : ℚ) := by
      push_cast
      apply (eq_div_iff hb).2
      nlinarith [h]
    exact ha.ne_rat _ heq
  have hn : n = q := by
    have hn' : n^2 = q^2 := by exact_mod_cast hq
    nlinarith
  subst q
  have hm : (m : ℝ)^2 = (p : ℝ)^2 := by nlinarith [h]
  have hm' : m^2 = p^2 := by exact_mod_cast hm
  constructor <;> nlinarith