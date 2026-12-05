import OMAStatements.S_mo_433591

theorem OMA.solution : type_of% @OMA.S_mo_433591.main := by
  intro n
  dsimp
  letI : NeZero (n+3) := ⟨by omega⟩
  constructor
  · simp
  constructor
  · intro i
    simp
  · constructor
    · intro i j h
      apply Fin.ext
      have hv := congrArg ZMod.val h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hv
    · intro z
      refine ⟨⟨z.val, ZMod.val_lt z⟩, ?_⟩
      exact ZMod.natCast_zmod_val z