import OMAStatements.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hn3 : 0 < n^3 := pow_pos hn _
  have hs : (Real.sqrt (n^3))^2 = n^3 := Real.sq_sqrt (le_of_lt hn3)
  have hh : (n^2/2)^2 ≤ (C*Real.sqrt (n^3))^2 := by
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 h
  rw [mul_pow, hs] at hh
  have hprod : n^3*(n-4*C^2) ≤ 0 := by nlinarith
  have hneg : n-4*C^2 ≤ 0 := nonpos_of_mul_nonpos_right hprod hn3
  linarith