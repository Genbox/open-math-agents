import OMAStatements.S_mo_81842

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w ht hpoint hw hweighted
  have hlo : (∫ x, Real.exp (-t) * w x ∂μ) ≤ ∫ x, Real.exp (-a x) * w x ∂μ := by
    apply integral_mono_ae (hw.const_mul _) hweighted
    filter_upwards [hpoint] with x hx
    apply mul_le_mul_of_nonneg_right _ hx.2.2
    apply Real.exp_le_exp.mpr
    linarith [hx.2.1]
  have hhi : (∫ x, Real.exp (-a x) * w x ∂μ) ≤ ∫ x, w x ∂μ := by
    apply integral_mono_ae hweighted hw
    filter_upwards [hpoint] with x hx
    have he : Real.exp (-a x) ≤ 1 := by
      simpa using Real.exp_le_exp.mpr (show -a x ≤ 0 by linarith [hx.1])
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hx.2.2]
  rw [integral_const_mul] at hlo
  exact ⟨hlo, hhi⟩