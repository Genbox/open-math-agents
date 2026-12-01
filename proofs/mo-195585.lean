import OMAStatements.S_mo_195585
open OMA.S_mo_195585

theorem OMA.solution : type_of% @OMA.S_mo_195585.main := by
  intro a δ _ _ _
  have hsymm : ∀ x : ℝ, integrand a (1 - x) = integrand a x := by
    intro x
    simp only [integrand, sub_sub_cancel]
    rw [mul_comm (a ^ (1 - x) - 1) (a ^ x - 1), mul_comm (1 - x) x]
  have h := intervalIntegral.integral_comp_sub_left (integrand a) 1 (a := δ) (b := 1)
  simp only [sub_self] at h
  simpa only [hsymm] using h