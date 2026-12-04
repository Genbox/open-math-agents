import OMAStatements.S_mo_407813

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have hc : Real.cosh x ≠ 0 := ne_of_gt (Real.cosh_pos x)
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have hf : Real.tanh = Real.sinh / Real.cosh := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  have hv : 1 - (Real.tanh x)^2 =
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x^2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [← hf, ← hv] at hd
  constructor
  · exact hd
  · have hd2 := (hasDerivAt_const x (1 : ℝ)).sub (hd.pow 2)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_sub] at hd2
    convert hd2 using 1 <;> rfl