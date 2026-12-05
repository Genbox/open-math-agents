import OMAStatements.S_mo_332592

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha0 ha1 hε
  dsimp only
  have he : {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε} =
      Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, y, ⟨hy0, hya⟩, hxy⟩
      refine ⟨hx0, le_min hx1 ?_⟩
      have hxy' := (abs_le.mp hxy).2
      linarith
    · rintro ⟨hx0, hxmin⟩
      have hx1 : x ≤ 1 := le_trans hxmin (min_le_left _ _)
      have hxa : x ≤ a + ε := le_trans hxmin (min_le_right _ _)
      refine ⟨⟨hx0, hx1⟩, ?_⟩
      by_cases hx : x ≤ a
      · exact ⟨x, ⟨hx0, hx⟩, by simpa using hε⟩
      · refine ⟨a, ⟨ha0, le_rfl⟩, ?_⟩
        rw [abs_of_nonneg (by linarith : 0 ≤ x - a)]
        linarith
  constructor
  · exact he
  · rw [he]
    simp [Real.volume_Icc]