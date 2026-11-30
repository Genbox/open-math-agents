import OMAStatements.S_mo_116940

theorem OMA.solution : type_of% @OMA.S_mo_116940.main := by
  intro p hp hroot hd
  have hc := Polynomial.eq_C_of_derivative_eq_zero hd
  have hcoeff : p.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hroot
  apply hp
  simpa [hcoeff] using hc