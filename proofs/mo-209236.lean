import OMAStatements.S_mo_209236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209236.main := by
  constructor
  · intro u v
    have h1 := Real.sin_sq_add_cos_sq u
    have h2 := Real.sin_sq_add_cos_sq v
    have hp := sq_nonneg (Real.cos u + Real.cos v + 1)
    have hq := sq_nonneg (Real.sin u - Real.sin v)
    rw [Real.cos_add]
    nlinarith
  · let t : ℝ := 2*Real.pi/3
    have hc : Real.cos t = -(1:ℝ)/2 := by
      dsimp [t]
      have he : 2*Real.pi/3 = Real.pi-Real.pi/3 := by ring
      rw [he, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have hs := Real.sin_sq_add_cos_sq t
    have hc2 : Real.cos (t+t) = -(1:ℝ)/2 := by
      rw [Real.cos_add]
      nlinarith
    exact ⟨t,t, by rw [hc,hc2]; norm_num⟩