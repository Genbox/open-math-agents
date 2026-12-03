import OMAStatements.S_mo_309672

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hf hinv hmid
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfa := hf a ha
  refine ⟨(a + f a) / 2, ⟨?_, ?_⟩, ?_⟩
  · linarith [hfa.1]
  · linarith [hfa.2]
  · rw [hmid a ha (f a) hfa, hinv a ha]
    ring