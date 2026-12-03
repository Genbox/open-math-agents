import OMAStatements.S_mo_335360

theorem OMA.solution : type_of% @OMA.S_mo_335360.main := by
  intro G _ _ _ n hd
  change Nat.card (powMonoidHom n : G →* G).ker = n
  rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right hd]