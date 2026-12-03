import OMAStatements.S_mo_304469

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ h f
  have hi : (∫ x, f (φ x) ∂μ) = ∫ x, f x ∂ν := h.integral_comp' f
  have hm : μ Set.univ = ν Set.univ := by
    have hh := congrArg (fun m : Measure X => m Set.univ) h.map_eq
    simpa [Measure.map_apply φ.measurable MeasurableSet.univ] using hh
  rw [hi, hm]