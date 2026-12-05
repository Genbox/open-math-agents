import OMAStatements.S_mo_440773

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  let g : ConnectedComponents X → ℝ := Quotient.lift f (by
    intro x y h
    apply hf
    exact ConnectedComponents.coe_eq_coe'.mp (Quotient.sound h))
  apply (Set.finite_range g).subset
  rintro _ ⟨x, rfl⟩
  exact ⟨ConnectedComponents.mk x, rfl⟩