import OMAStatements.S_mo_147431

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  intro Q hQ N
  obtain ⟨k, hk⟩ := hQ
  refine ⟨k, 1, Finset.Icc 1 (N + 1), ?_, ?_⟩
  · simp
  · intro n hn
    refine ⟨(Finset.mem_Icc.mp hn).1, k, hk, ?_⟩
    simp