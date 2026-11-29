import OMAStatements.S_mo_67553

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  refine ⟨fun R _ fx gx a b => by ring, ?_⟩
  intro n hn f g
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set mf := (∑ j, f j) / n with hmf
  set mg := (∑ j, g j) / n with hmg
  have e1 : ∑ i, (f i - mf) * (g i - mg) =
      ∑ i, f i * g i - mg * ∑ i, f i - mf * ∑ i, g i + n * (mf * mg) := by
    have : ∀ i, (f i - mf) * (g i - mg) = f i * g i - mg * f i - mf * g i + mf * mg := by
      intro i; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
    ring
  have hf : ∑ j, f j = n * mf := by rw [hmf]; field_simp
  have hg : ∑ j, g j = n * mg := by rw [hmg]; field_simp
  rw [e1, hf, hg]
  field_simp
  ring
