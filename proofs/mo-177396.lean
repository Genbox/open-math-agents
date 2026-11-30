import OMAStatements.S_mo_177396

theorem OMA.solution : type_of% @OMA.S_mo_177396.main := by
  intro z
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    have hz : 1 < ‖z‖ := lt_of_not_ge h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hz
    have hbound := hC n
    rw [norm_pow] at hbound
    linarith
  · intro hz
    refine ⟨1, ?_⟩
    intro n
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz