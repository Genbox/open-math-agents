import OMAStatements.S_mo_217990

open OMA.S_mo_217990

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    by_cases hx : 0 ≤ x
    · have hq : flux3 x = x^2 := by simp [flux3, abs_of_nonneg hx, pow_two]
      rw [hq, fluxThreeHalves, if_pos (sq_nonneg x), Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
    · have hx' : x < 0 := lt_of_not_ge hx
      have hp : x * |x| < 0 := mul_neg_of_neg_of_pos hx' (abs_pos.mpr hx'.ne)
      have hsq : -(x*|x|) = (-x)^2 := by rw [abs_of_neg hx']; ring
      change (if 0 ≤ x*|x| then Real.sqrt (x*|x|) else -Real.sqrt (-(x*|x|))) = x
      rw [if_neg (not_le_of_gt hp)]
      rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : 0 ≤ -x)]
      ring
  · intro y
    by_cases hy : 0 ≤ y
    · have hroot := Real.sq_sqrt hy
      simp only [fluxThreeHalves, if_pos hy, flux3, abs_of_nonneg (Real.sqrt_nonneg y)]
      nlinarith
    · have hy' : y < 0 := lt_of_not_ge hy
      have hroot := Real.sq_sqrt (show 0 ≤ -y by linarith)
      simp only [fluxThreeHalves, if_neg hy, flux3, abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-y))]
      nlinarith