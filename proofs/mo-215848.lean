import OMAStatements.S_mo_215848

open OMA.S_mo_215848

theorem OMA.solution : type_of% @OMA.S_mo_215848.main := by
  have hs (t : ℝ) : Real.sqrt (4*(2+t^2))/2 = Real.sqrt (2+t^2) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have ha0 (t : ℝ) : area v0 v1 (middle t) = Real.sqrt (4*(2+t^2))/2 := by
    have hcross : crossSq v0 v1 (middle t) = 4*(2+t^2) := by
      simp [crossSq, v0, v1, middle]; ring
    simp only [area, hcross]
  have ha1 (t : ℝ) : area v1 v2 (middle t) = Real.sqrt (4*(2+t^2))/2 := by
    have hcross : crossSq v1 v2 (middle t) = 4*(2+t^2) := by
      simp [crossSq, v1, v2, middle]; ring
    simp only [area, hcross]
  have ha2 (t : ℝ) : area v2 v3 (middle t) = Real.sqrt (4*(2+t^2))/2 := by
    have hcross : crossSq v2 v3 (middle t) = 4*(2+t^2) := by
      simp [crossSq, v2, v3, middle]; ring
    simp only [area, hcross]
  have ha3 (t : ℝ) : area v3 v0 (middle t) = Real.sqrt (4*(2+t^2))/2 := by
    have hcross : crossSq v3 v0 (middle t) = 4*(2+t^2) := by
      simp [crossSq, v3, v0, middle]; ring
    simp only [area, hcross]
  have htotal (t : ℝ) : total t = 4*Real.sqrt (2+t^2) := by
    simp only [total, ha0, ha1, ha2, ha3, hs]
    ring
  refine ⟨by change (1 : ℝ)+1 ≠ -1 + -1; norm_num, htotal, ?_⟩
  intro t
  rw [htotal, htotal]
  norm_num only [zero_pow, add_zero]
  constructor
  · have h := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2+t^2 by nlinarith [sq_nonneg t])
    linarith
  · constructor
    · intro h
      have hsq1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2+t^2 by positivity)
      have hsq2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hp1 := Real.sqrt_nonneg (2+t^2)
      have hp2 := Real.sqrt_nonneg 2
      nlinarith [sq_nonneg t]
    · rintro rfl
      simp