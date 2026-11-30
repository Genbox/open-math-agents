import OMAStatements.S_mo_184588

theorem OMA.solution : type_of% @OMA.S_mo_184588.main := by
  intro E _ _ x ε hε
  let t := min (ε / 2) (1 / (‖x‖ + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have hte : t < ε := by
    have h := min_le_left (ε / 2) (1 / (‖x‖ + 1))
    dsimp [t]
    linarith
  have hp : 0 ≤ ‖x‖ + 1 := by positivity
  have hi : (1 / (‖x‖ + 1)) * (‖x‖ + 1) = 1 := by field_simp
  have hbound : t * (‖x‖ + 1) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (1 / (‖x‖ + 1))) hp
    dsimp [t]
    linarith
  refine ⟨t, ht, hte, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith