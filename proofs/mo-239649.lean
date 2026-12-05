import OMAStatements.S_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have h : f/g-z = (f-z*g)/g := by field_simp
  rw [h, Complex.normSq_div, Complex.normSq_div]
  have hgpos : 0 < Complex.normSq g := Complex.normSq_pos.mpr hg
  have hf : 0 ≤ Complex.normSq f := Complex.normSq_nonneg _
  have hz : 0 ≤ Complex.normSq z := Complex.normSq_nonneg _
  have h1 : Complex.normSq g ≠ 0 := ne_of_gt hgpos
  have h2 : Complex.normSq f + Complex.normSq g ≠ 0 := by positivity
  have h3 : 1 + Complex.normSq z ≠ 0 := by positivity
  have h4 : 1 + Complex.normSq f / Complex.normSq g ≠ 0 := by positivity
  field_simp
  <;> ring