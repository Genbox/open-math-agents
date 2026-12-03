import OMAStatements.S_mo_393556

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  constructor
  · intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      constructor
      · exact Complex.exp_ne_zero z
      · rw [Complex.norm_exp]
        have h := (Real.exp_le_exp).2 hz
        simpa using h
    · rintro ⟨hw, hn⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log hw⟩
      rw [Complex.log_re]
      exact Real.log_nonpos (norm_nonneg w) hn
  · intro z n
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    ring