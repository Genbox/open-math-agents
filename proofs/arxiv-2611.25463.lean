import OMAStatements.S_arxiv_2611_25463

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25463.main := by
  intro a c γ ha hc hγ hγ1
  constructor
  · intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : 0 < a + (t : ℝ) := by positivity
    have h2 : 0 < a + ((t+1 : ℕ) : ℝ) := by positivity
    push_cast
    have h2' : 0 < a + ((t : ℝ) + 1) := by linarith
    apply (div_le_iff₀ h1).2
    rw [show (a+1)/a * (c/(a+((t:ℝ)+1))) * (a+t) =
      ((a+1)*c*(a+t))/(a*(a+((t:ℝ)+1))) by field_simp]
    apply (le_div_iff₀ (mul_pos ha h2')).2
    have hct : 0 ≤ c * (t:ℝ) := mul_nonneg (le_of_lt hc) ht
    nlinarith
  · have h1 : 0 < 1 - γ := by linarith
    constructor
    · intro h
      apply (div_lt_iff₀ h1).2
      have h' : γ * (a + 1) < a := by
        have := (div_lt_iff₀ ha).1 (show γ * (a+1) / a < 1 by simpa [mul_div_assoc] using h)
        simpa using this
      nlinarith
    · intro h
      have h' := (div_lt_iff₀ h1).1 h
      have h'' : γ * (a+1) < a := by nlinarith
      have := (div_lt_iff₀ ha).2 (show γ * (a+1) < 1*a by simpa using h'')
      simpa [mul_div_assoc] using this