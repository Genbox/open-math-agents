import OMAStatements.S_mo_160324

theorem OMA.solution : type_of% @OMA.S_mo_160324.main := by
  intro A _ f g M hf hg
  calc
    ‖f * f - g * g‖ = ‖f * (f - g) + (f - g) * g‖ := by
      congr 1
      noncomm_ring
    _ ≤ ‖f * (f - g)‖ + ‖(f - g) * g‖ := norm_add_le _ _
    _ ≤ ‖f‖ * ‖f - g‖ + ‖f - g‖ * ‖g‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 2 * M * ‖f - g‖ := by
      have h := norm_nonneg (f - g)
      nlinarith [mul_nonneg (sub_nonneg.mpr hf) h, mul_nonneg (sub_nonneg.mpr hg) h]