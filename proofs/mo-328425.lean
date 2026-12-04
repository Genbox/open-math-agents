import OMAStatements.S_mo_328425

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hs
  constructor
  · change Function.Injective (QuotientGroup.lift K ((QuotientGroup.mk' L).comp f) _)
    apply (QuotientGroup.injective_lift_iff K _ _).2
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact h
  · exact QuotientGroup.map_surjective_of_surjective K L f hs h.le