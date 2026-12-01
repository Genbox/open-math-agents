import OMAStatements.S_mo_224818

theorem OMA.solution : type_of% @OMA.S_mo_224818.main := by
  intro n a μ hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  <;> ring