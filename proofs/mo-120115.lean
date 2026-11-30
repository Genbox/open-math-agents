import OMAStatements.S_mo_120115
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  constructor
  · norm_num [integral_const, Measure.real]
  · have h := integral_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) (c := (1:ℝ)) (by norm_num)
    have he : (∫ t : ℝ in Ioi (1:ℝ), 1/t^2) = ∫ t : ℝ in Ioi (1:ℝ), t^(-2:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp
      have ht1 : 1 < t := ht
      rw [show (-2:ℝ) = -(2:ℝ) by norm_num, Real.rpow_neg (le_of_lt (by linarith : 0 < t))]
      simp
    rw [he]
    norm_num at h ⊢
    exact h