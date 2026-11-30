import OMAStatements.S_mo_115992

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h1 : IntervalIntegrable (fun t : ℝ => 2*t) volume 0 x :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 x :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  · intro x hx hx1
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (x-1/2), mul_nonneg hx (sub_nonneg.mpr hx1)]
  · norm_num