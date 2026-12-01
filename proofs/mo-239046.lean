import OMAStatements.S_mo_239046

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hr : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id
  have he : Tendsto (fun r : ℝ => Real.exp (r / 2) / 2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2
      (Real.tendsto_exp_atTop.comp hr)
  have hc : Tendsto (fun r : ℝ => Real.cosh (r / 2)) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ he
    filter_upwards with r
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(r / 2))
    linarith
  have hi : Tendsto (fun r : ℝ => (Real.cosh (r / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hc
  have hp : Tendsto (fun r : ℝ => ((Real.cosh (r / 2))⁻¹) ^ 4) atTop (𝓝 0) := by
    simpa using hi.pow 4
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr0
  have hs : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
    conv_lhs => rw [show r = 2 * (r / 2) by ring, Real.sinh_two_mul]
  have ha : Real.sinh (r / 2) ≠ 0 := Real.sinh_ne_zero.mpr (by positivity)
  have hb : Real.cosh (r / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  rw [hs]
  field_simp