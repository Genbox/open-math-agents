import OMAStatements.S_mo_156686

theorem OMA.solution : type_of% @OMA.S_mo_156686.main := by
  intro R K _ _ I e
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk I), ?_, ?_⟩
  · intro r
    change e ((Ideal.Quotient.mk I) r) = 0 ↔ r ∈ I
    constructor
    · intro h
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      apply e.injective
      simpa using h
    · intro h
      have hz := Ideal.Quotient.eq_zero_iff_mem.mpr h
      simp [hz]
  · exact e.surjective.comp Ideal.Quotient.mk_surjective