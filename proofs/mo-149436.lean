import OMAStatements.S_mo_149436

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  dsimp only
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => 3 * Real.exp (-x ^ 2)) (-6 * x * Real.exp (-x ^ 2)) x := by
    have hx := (((hasDerivAt_id x).pow 2).neg.exp.const_mul (3 : ℝ))
    simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hx
    have heq : -6 * x * Real.exp (-x ^ 2) = 3 * (Real.exp (-x ^ 2) * -(2 * x)) := by ring
    rw [heq]
    exact hx
  have hder : deriv (fun x : ℝ => 3 * Real.exp (-x ^ 2)) = fun x => -6 * x * Real.exp (-x ^ 2) := by
    funext x
    exact (hd x).deriv
  have hdd : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x ^ 2)) (-6) 0 := by
    have hx := (((hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)).mul (((hasDerivAt_id (0 : ℝ)).pow 2).neg.exp))
    norm_num [Pi.neg_apply, Pi.pow_apply] at hx
    have heq : (fun x : ℝ => -6 * x * Real.exp (-x ^ 2)) = (fun y : ℝ => -(6 * y)) * (fun x : ℝ => Real.exp (-x ^ 2)) := by
      funext y
      simp only [Pi.mul_apply]
      ring
    rw [heq]
    exact hx
  constructor
  · norm_num
  constructor
  · intro x
    have h : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    nlinarith
  · rw [hder, hdd.deriv]
    norm_num