import OMAStatements.S_mo_89044

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  dsimp only
  let c : ℝ := 1 / Real.sqrt 2
  have h1 (x : ℝ) : deriv (fun t : ℝ => c / Real.cosh t) x =
      (-c * Real.sinh x) / (Real.cosh x)^2 := by
    have h := (hasDerivAt_const x c).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have he : ((fun _ : ℝ => c) / Real.cosh) = (fun t => c / Real.cosh t) := rfl
    rw [he] at h
    simpa only [zero_mul, zero_sub, neg_mul] using h.deriv
  have hfun : deriv (fun t : ℝ => c / Real.cosh t) =
      fun x => (-c * Real.sinh x) / (Real.cosh x)^2 := funext h1
  change deriv (deriv (fun x : ℝ => c / Real.cosh x)) 0 + (c / Real.cosh 0)^3 ≠ c / Real.cosh 0
  rw [hfun]
  have h2 : deriv (fun x : ℝ => (-c * Real.sinh x) / (Real.cosh x)^2) 0 = -c := by
    have h := ((hasDerivAt_const (0 : ℝ) (-c)).mul (Real.hasDerivAt_sinh 0)).div
      ((Real.hasDerivAt_cosh 0).pow 2) (by norm_num)
    convert h.deriv using 1 <;> norm_num
  rw [h2]
  norm_num only [Real.cosh_zero, div_one]
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  dsimp [c]
  field_simp
  nlinarith