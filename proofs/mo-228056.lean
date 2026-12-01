import OMAStatements.S_mo_228056

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · subst x
      left
      simpa using h
    · subst x
      right
      simpa using h
  · rintro (h | h)
    · refine ⟨0, Or.inl rfl, ?_⟩
      simpa using h
    · refine ⟨1, Or.inr rfl, ?_⟩
      simpa using h