import OMAStatements.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  classical
  intro G
  by_cases h : ∀ a b, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push_neg at h
    obtain ⟨a, b, hab, hn⟩ := h
    have hc : ∃ c : Fin 4, a ≠ c ∧ b ≠ c := by
      fin_cases a <;> fin_cases b
      all_goals try norm_num at hab
      all_goals first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
        exact ⟨2, by decide, by decide⟩
    obtain ⟨c, hac, hbc⟩ := hc
    exact ⟨a, b, c, hab, hac, hbc, fun ht => hn ht.1⟩