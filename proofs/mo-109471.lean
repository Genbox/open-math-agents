import OMAStatements.S_mo_109471

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  let v : H := (c / ‖b‖ ^ 2) • b
  have hn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
  have hv : inner ℝ b v = c := by
    dsimp [v]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ c hn
  refine ⟨hv, ?_⟩
  intro hx
  have horth : inner ℝ (x - v) v = 0 := by
    have hz : inner ℝ b (x - v) = 0 := by simp [inner_sub_right, hx, hv]
    have hz2 : inner ℝ (x - v) b = 0 := (real_inner_comm _ _).trans hz
    change inner ℝ (x - v) ((c / ‖b‖ ^ 2) • b) = 0
    rw [inner_smul_right, hz2, mul_zero]
  have hpy := norm_add_sq_real (x - v) v
  rw [horth] at hpy
  change ‖x‖ ^ 2 = ‖v‖ ^ 2 + ‖x - v‖ ^ 2
  simpa [add_comm] using hpy