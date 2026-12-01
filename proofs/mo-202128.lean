import OMAStatements.S_mo_202128

 theorem OMA.solution : type_of% @OMA.S_mo_202128.main := by
  intro a m h hm ha
  dsimp only [Nat.rec]
  exact Nat.pow_totient_mod hm ha