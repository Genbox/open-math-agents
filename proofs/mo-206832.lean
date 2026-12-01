import OMAStatements.S_mo_206832

open OMA.S_mo_206832

theorem OMA.solution : type_of% @OMA.S_mo_206832.main := by
  intro ε hε
  let t := min (1/2 : ℝ) (ε/16)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hte : t ≤ ε/16 := min_le_right _ _
  refine ⟨t, ht, ht1, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have h2 : Real.sqrt (4*t^2) = 2*t := by
    rw [show 4*t^2 = (2*t)^2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have h8 : Real.sqrt (8*t^2) ≤ 3*t := by
    have hsq := Real.sq_sqrt (show 0 ≤ 8*t^2 by positivity)
    have hs := Real.sqrt_nonneg (8*t^2)
    nlinarith [sq_nonneg (Real.sqrt (8*t^2) + 3*t)]
  simp only [euclid, Prod.fst, Prod.snd]
  have hzero : (1-t-(1-t))^2 + (1-t-(1+t))^2 = 4*t^2 := by ring
  have hzero' : (1-t-(1+t))^2 + (1-t-(1-t))^2 = 4*t^2 := by ring
  have hdiag : (1-t-(1+t))^2 + (1-t-(1+t))^2 = 8*t^2 := by ring
  rw [hzero, hzero', hdiag, h2]
  linarith