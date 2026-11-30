import OMAStatements.S_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  let p : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let q : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  obtain ⟨x, hx⟩ := hf p
  obtain ⟨y, hy⟩ := hf q
  have hc : p*q = q*p := by
    rw [← hx, ← hy, ← map_mul, ← map_mul, mul_comm x y]
  have hn : p*q ≠ q*p := by decide
  exact hn hc