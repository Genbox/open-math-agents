import OMAStatements.S_mo_160270

theorem OMA.solution : type_of% @OMA.S_mo_160270.main := by
  intro p _ n f
  rw [← sum_pow_char p Finset.univ f]
  exact pow_eq_zero_iff (Fact.out : Nat.Prime p).ne_zero