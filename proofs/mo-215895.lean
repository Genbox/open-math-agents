import OMAStatements.S_mo_215895

theorem OMA.solution : type_of% @OMA.S_mo_215895.main := by
  intro edges he
  refine ⟨fun i => i % 2, ?_, ?_⟩
  · intro i; dsimp only; have h := Nat.mod_lt i (by omega : 0 < 2); omega
  · intro e h
    obtain ⟨i, rfl⟩ := he e h
    refine ⟨i, by simp, i+1, by simp, ?_⟩
    dsimp only
    have hi := Nat.mod_lt i (by omega : 0 < 2)
    omega