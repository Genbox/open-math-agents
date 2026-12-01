import OMAStatements.S_mo_205906

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_205906.main := by
  have hc := integral_mul_cexp_neg_mul_sq (b := (1 : ℂ)) (by norm_num)
  have hr : (∫ x : ℝ in Ioi 0, x * Real.exp (-x^2)) = 1/2 := by
    have h : ((∫ x : ℝ in Ioi 0, x * Real.exp (-x^2) : ℝ) : ℂ) = 1/2 := by
      calc
        _ = ∫ x : ℝ in Ioi 0, ((x * Real.exp (-x^2) : ℝ) : ℂ) := (integral_complex_ofReal).symm
        _ = 1 / 2 := by simpa using hc
    have h' := congrArg Complex.re h
    simpa using h'
  have heq : (∫ x : ℝ in Ioi 0, (x^2 * Real.exp (-x^2)) / Real.sqrt (x^2)) =
      (∫ x : ℝ in Ioi 0, x * Real.exp (-x^2)) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hx]
    field_simp
  rw [heq, hr]
  field_simp
  norm_num