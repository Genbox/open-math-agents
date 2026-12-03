import OMAStatements.S_mo_321849

theorem OMA.solution : type_of% @OMA.S_mo_321849.main := by
  dsimp only
  let I : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X^2}
  change (Ideal.Quotient.mk I Polynomial.X) ≠ 0 ∧ (Ideal.Quotient.mk I Polynomial.X)^2 = 0
  constructor
  · intro hz
    have hi : (Polynomial.X : Polynomial ℂ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hd : (Polynomial.X : Polynomial ℂ)^2 ∣ Polynomial.X := Ideal.mem_span_singleton.mp hi
    have hdeg := Polynomial.natDegree_le_of_dvd hd (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℂ) ≠ 0)
    norm_num at hdeg
  · rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)