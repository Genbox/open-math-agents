import OMAStatements.S_mo_132854

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη hJ hK
  constructor
  · intro e f h
    by_cases he : e = 0
    · subst e
      have hf : f ≠ 0 := h.resolve_left (not_ne_iff.mpr rfl)
      simpa using hη f hf
    · by_cases hf : f = 0
      · subst f
        simpa using hω e he
      · exact add_pos (hω e he) (hη f hf)
  · intro e₁ e₂ f₁ f₂
    rw [hJ, hK]