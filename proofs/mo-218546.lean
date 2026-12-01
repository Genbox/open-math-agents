import OMAStatements.S_mo_218546

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hn : 0 < Complex.normSq (1 - z) := by
    rw [Complex.normSq_apply] at hz ⊢
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    nlinarith [sq_nonneg z.im, sq_nonneg (1 - z.re)]
  rw [Complex.div_im, ← sub_div]
  apply div_pos ?_ hn
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] at hz ⊢
  nlinarith