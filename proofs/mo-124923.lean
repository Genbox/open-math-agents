import OMAStatements.S_mo_124923

open OMA.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : e0 0 = 1 := by
    have h := tsum_geometric_of_norm_lt_one (ξ := (0:ℝ)) (by norm_num)
    simpa [e0] using h
  have hx' : e0 x = (1-x)⁻¹ := by
    exact tsum_geometric_of_norm_lt_one (by simpa using hx)
  have hp := hasProd_single (f := fun i : ℕ => e0 (x*(0:ℝ)^i)) 0 (by
    intro i hi
    have hi' : 0 < i := Nat.pos_of_ne_zero hi
    simp [zero_pow hi, h0])
  simpa [hx'] using hp