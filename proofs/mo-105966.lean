import OMAStatements.S_mo_105966

theorem OMA.solution : type_of% @OMA.S_mo_105966.main := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]
      exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.two_dvd_centralBinom_succ n)