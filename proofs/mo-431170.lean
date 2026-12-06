import OMAStatements.S_mo_431170

theorem OMA.solution : type_of% @OMA.S_mo_431170.main := by
  intro a b c
  simpa [eq_comm] using (Int.gcd_dvd_iff (a := (a : ℤ)) (b := (b : ℤ)) (n := c)).symm