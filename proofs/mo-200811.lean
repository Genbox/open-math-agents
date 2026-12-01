import OMAStatements.S_mo_200811

 theorem OMA.solution : type_of% @OMA.S_mo_200811.main := by
  intro Ω _ μ _ Z hZ m hm
  apply (le_div_iff₀ hm).2
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => (Z ω : ℝ)) := Filter.Eventually.of_forall (fun ω => Nat.cast_nonneg _)
  have h := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hnonneg hZ m
  simpa only [mul_comm] using h