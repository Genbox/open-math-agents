import OMAStatements.S_mo_173520

theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b h hA hB
  have hf := (frobeniusNumber_iff.mp (frobeniusNumber_pair h hA hB))
  simp only [AddSubmonoid.mem_closure_pair, nsmul_eq_mul, Nat.cast_id] at hf
  constructor
  · rintro ⟨i, j, hij⟩
    exact hf.1 ⟨i, j, hij.symm⟩
  · intro k hk
    obtain ⟨i, j, hij⟩ := hf.2 k hk
    exact ⟨i, j, hij.symm⟩