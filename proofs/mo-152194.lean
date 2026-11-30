import OMAStatements.S_mo_152194

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  have hab : 0 < |a| := abs_pos.mpr ha
  constructor
  · intro k hk
    rw [abs_mul]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast (Int.one_le_abs hk)
    nlinarith
  constructor
  · exact ⟨1, by norm_num, by simp⟩
  · field_simp