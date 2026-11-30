import OMAStatements.S_mo_131165
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_131165.main := by
  intro h
  have hk : (fun q : ℝ => (|q - 1| ^ (3 / 4 : ℝ) * |q - 1| ^ (3 / 4 : ℝ))⁻¹) = (fun q : ℝ => |q - 1| ^ (-(3 / 2 : ℝ))) := by
    funext q
    rw [← Real.rpow_add' (abs_nonneg _) (by norm_num : (3 / 4 : ℝ) + 3 / 4 ≠ 0)]
    rw [← Real.rpow_neg (abs_nonneg _)]
    norm_num
  rw [hk] at h
  have hs : Integrable (fun t : ℝ => |t| ^ (-(3 / 2 : ℝ))) := by
    simpa using h.comp_add_right (1 : ℝ)
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
    apply hs.integrableOn.congr_fun
    · intro t ht
      simp [abs_of_pos ht.1]
    · exact measurableSet_Ioo
  have bad : (-1 : ℝ) < -(3 / 2 : ℝ) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hi
  norm_num at bad