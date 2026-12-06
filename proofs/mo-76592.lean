import OMAStatements.S_mo_76592

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α inst S θ
  have hs : ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ ≤ ∑ i ∈ S, |θ i| := by
    calc
      ‖∑ i ∈ S, (Complex.exp (Complex.I * θ i) - 1)‖ ≤
          ∑ i ∈ S, ‖Complex.exp (Complex.I * θ i) - 1‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, |θ i| := by
        apply Finset.sum_le_sum
        intro i hi
        simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ i))
  simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, Complex.ofReal_natCast] at hs
  have ht := norm_sub_norm_le (S.card : ℂ) (∑ i ∈ S, Complex.exp (Complex.I * θ i))
  rw [norm_sub_rev] at ht
  simp only [Complex.norm_natCast] at ht
  linarith