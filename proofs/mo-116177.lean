import OMAStatements.S_mo_116177

theorem OMA.solution : type_of% @OMA.S_mo_116177.main := by
  intro n r hr z hz hne
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    rw [Complex.log_re]
    apply Real.log_le_log (norm_pos_iff.mpr (hne i hi))
    calc
      ‖z^i + ((i-1 : ℕ) : ℂ)‖ ≤ ‖z^i‖ + ‖((i-1 : ℕ) : ℂ)‖ := norm_add_le _ _
      _ = r^i + ((i-1 : ℕ) : ℝ) := by simp [norm_pow, hz]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Complex.log_re]
    have hpos : 0 ≤ r^i + ((i-1 : ℕ) : ℝ) := by positivity
    have hc : (r : ℂ)^i + ((i-1 : ℕ) : ℂ) = ((r^i + ((i-1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.norm_real, Real.norm_of_nonneg hpos]