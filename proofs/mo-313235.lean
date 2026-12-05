import OMAStatements.S_mo_313235

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L hL1 hL2
  have hL : 0 < L := lt_trans Real.pi_pos hL1
  constructor
  · have hp : 0 < Real.pi/L := div_pos Real.pi_pos hL
    have hp1 : Real.pi/L < 1 := (div_lt_one hL).2 hL1
    nlinarith
  · intro n hn
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hq : 1 ≤ ((n:ℝ)*Real.pi)/L := (one_le_div hL).2 (by nlinarith [Real.pi_pos])
    nlinarith