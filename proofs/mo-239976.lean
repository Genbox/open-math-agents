import OMAStatements.S_mo_239976

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro a b h
  by_cases hb : b = 0
  · subst b
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · have hi : Irrational ((b : ℝ) * Real.sqrt 2) := irrational_sqrt_two.ratCast_mul hb
    have he : (b : ℝ) * Real.sqrt 2 = ((-a : ℚ) : ℝ) := by push_cast; linarith
    exact False.elim (hi ⟨-a, he.symm⟩)