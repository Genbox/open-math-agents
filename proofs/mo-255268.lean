import OMAStatements.S_mo_255268
open Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have h : (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) = 3*π/4 := by
    have hrec := integral_cos_pow (a := (0 : ℝ)) (b := 2*π) 2
    simp only [Nat.cast_ofNat, sin_zero, sin_two_pi, mul_zero, sub_zero, zero_div, zero_add,
      integral_cos_sq, cos_zero, cos_two_pi, zero_mul, sub_self, sub_zero] at hrec
    linarith
  refine ⟨h, ?_⟩
  intro C hC
  rw [h] at hC
  have hp : 0 < π := Real.pi_pos
  nlinarith [sq_nonneg (C^2)]