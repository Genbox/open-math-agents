import OMAStatements.S_mo_48724

theorem OMA.solution : type_of% @OMA.S_mo_48724.main := by
  dsimp
  constructor
  · simp
  constructor
  · simp [Real.sin_pi]
  constructor
  · intro x
    constructor
    · have h := ((hasDerivAt_id x).const_mul Real.pi).sin
      simp only [id_eq, mul_one] at h
      have he : Real.cos (Real.pi*x)*Real.pi = Real.pi*Real.cos (Real.pi*x) := by ring
      rw [he] at h
      exact h
    · have h := (((hasDerivAt_id x).const_mul Real.pi).cos).const_mul Real.pi
      simp only [id_eq, mul_one] at h
      have he : Real.pi*(-Real.sin (Real.pi*x)*Real.pi) = -Real.pi^2*Real.sin (Real.pi*x) := by ring
      rw [he] at h
      exact h
  constructor
  · intro n; ring
  · intro m
    have hm : (m:ℝ)+1 ≠ 0 := by positivity
    have he : ((m:ℝ)+1)/(2*((m:ℝ)+1)) = 1/2 := by field_simp <;> ring
    rw [he]
    have hpi : Real.pi * (1/2:ℝ) = Real.pi/2 := by ring
    rw [hpi, Real.sin_pi_div_two]
    norm_num