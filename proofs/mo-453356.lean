import OMAStatements.S_mo_453356

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by tauto
    refine ⟨-b⁻¹, 0, ?_⟩
    field_simp <;> ring
  · refine ⟨0, a⁻¹, ?_⟩
    field_simp <;> ring