import OMAStatements.S_mse_5102549

open OMA.S_mse_5102549 Set

private theorem quarter (rho : ℝ → ℝ) (t : ℝ) (h : rho (t+Real.pi/2) = rho t) :
    point rho (t+Real.pi/2) = quarterTurn (point rho t) := by
  unfold point quarterTurn
  rw [h,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
  exact Prod.ext (by ring) rfl

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hperiod r hr hmin
  let f := fun t : ℝ => rho t-rho (t+Real.pi/2)
  have hcf : Continuous f := hcont.sub (hcont.comp (continuous_id.add continuous_const))
  have hmid : f (Real.pi/2) = -(f 0) := by
    dsimp [f]
    rw [show Real.pi/2+Real.pi/2=0+Real.pi by ring,hperiod,zero_add]
    ring
  have hpi : (0:ℝ) ≤ Real.pi/2 := by positivity
  have hroot : ∃ t ∈ Icc 0 (Real.pi/2), f t = 0 := by
    rcases le_total (f 0) 0 with h | h
    · exact intermediate_value_Icc hpi hcf.continuousOn ⟨h,by linarith only [hmid,h]⟩
    · exact intermediate_value_Icc' hpi hcf.continuousOn ⟨by linarith only [hmid,h],h⟩
  obtain ⟨t,_,ht⟩ := hroot
  have ht' : rho (t+Real.pi/2) = rho t := by dsimp [f] at ht; linarith
  have hp₀ : t+Real.pi/2+Real.pi/2=t+Real.pi := by ring
  have hp₁ : t+Real.pi+Real.pi/2=t+3*Real.pi/2 := by ring
  have hp₂ : t+3*Real.pi/2=t+Real.pi/2+Real.pi := by ring
  refine ⟨t,quarter rho t ht',?_,?_,?_⟩
  · rw [← hp₀]
    apply quarter
    rw [hp₀,hperiod,ht']
  · rw [← hp₁]
    apply quarter
    rw [hp₁,hp₂,hperiod,ht',hperiod]
  · rw [quarter rho t ht']
    have he : sqDist (point rho t) (quarterTurn (point rho t)) = 2*(rho t)^2 := by
      unfold sqDist point quarterTurn
      linear_combination 2*(rho t)^2*Real.sin_sq_add_cos_sq t
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hmin t)) (show 0 ≤ rho t+r by linarith [hmin t])]