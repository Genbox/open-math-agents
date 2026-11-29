import OMAStatements.S_arxiv_2610_41534

open OMA.S_arxiv_2610_41534

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41534.main := by
  intro a ha
  let f : ℝ → ℝ := fun x => x ^ a * (1-x)
  have hc : Continuous f := (Real.continuous_rpow_const ha.le).mul (continuous_const.sub continuous_id)
  have ha1 : 0 < a+1 := by linarith
  have ht : 0 < a/(a+1) := div_pos ha ha1
  have ht1 : a/(a+1) < 1 := (div_lt_one ha1).2 (by linarith)
  have hd (x : ℝ) (hx : 0 < x) :
      deriv f x = x ^ (a-1) * (a-(a+1)*x) := by
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inl hx.ne')).mul
      ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
    have hp : x ^ (a-1) * x = x ^ a := by
      rw [Real.rpow_sub_one hx.ne', div_mul_cancel₀ _ hx.ne']
    change HasDerivAt f (a * x ^ (a-1) * (1-x) + x ^ a * (0-1)) x at h
    rw [h.deriv]
    rw [← hp]
    ring
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 (a/(a+1))) hc.continuousOn
    intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    rw [hd x hx.1]
    apply mul_pos (Real.rpow_pos_of_pos hx.1 _)
    have hh := (lt_div_iff₀ ha1).mp hx.2
    nlinarith
  · apply StrictAntiOn.antitoneOn
    apply strictAntiOn_of_deriv_neg (convex_Icc (a/(a+1)) 1) hc.continuousOn
    intro x hx
    simp only [interior_Icc, Set.mem_Ioo] at hx
    have hx0 : 0 < x := lt_trans ht hx.1
    rw [hd x hx0]
    apply mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx0 _)
    have hh := (div_lt_iff₀ ha1).mp hx.1
    nlinarith