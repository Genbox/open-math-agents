import OMAStatements.S_mo_265360

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x hq hc hx
  constructor
  · intro h
    have hdiv : q ∣ a * x := Nat.dvd_of_mod_eq_zero h
    have hqx : q ∣ x := hc.symm.dvd_of_dvd_mul_left hdiv
    exact Nat.eq_zero_of_dvd_of_lt hqx hx
  · rintro rfl
    simp