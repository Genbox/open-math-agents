import OMAStatements.S_mo_429175

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
  · refine ⟨1, 0, Or.inl (by norm_num), ![1,0,0], ?_, ?_⟩
    · intro hx
      have := congrFun hx 0
      norm_num at this
    · simp [Fin.sum_univ_succ, h.1]
  · refine ⟨B 0 0, A 0 0, ?_, ![1,0,0], ?_, ?_⟩
    · tauto
    · intro hx
      have := congrFun hx 0
      norm_num at this
    · simp [Fin.sum_univ_succ]
      ring