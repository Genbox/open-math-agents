import OMAStatements.S_mo_225732

 theorem OMA.solution : type_of% @OMA.S_mo_225732.main := by
  intro n g
  constructor
  · rintro ⟨hn, hs⟩ i
    refine ⟨hn i, ?_⟩
    simpa using hs {i} (by simp)
  · intro h
    refine ⟨fun i => (h i).1, ?_⟩
    intro S hS
    by_cases he : S.Nonempty
    · have hc : S.card = 1 := by have := Finset.card_pos.mpr he; omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
      simpa using (h i).2
    · have he' : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [he']