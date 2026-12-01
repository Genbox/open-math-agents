import OMAStatements.S_mo_201564

theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max (1-M) 1) hx
  refine ⟨n, ?_, ?_⟩
  · intro h
    subst n
    simp at hn
  · have h := le_max_left (1-M) (1:ℝ)
    simp only [pow_zero]
    linarith