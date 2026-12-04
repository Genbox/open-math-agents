import OMAStatements.S_mo_418004
open Set MeasureTheory OMA.S_mo_418004

theorem OMA.solution : type_of% @OMA.S_mo_418004.main := by
  intro f c hf hc he
  have hne : ∀ x, f x ≠ 0 := by
    intro x hx
    have := he x
    rw [hx] at this
    norm_num at this
    linarith
  have hsep : (∀ x ∈ Ioo (-1 : ℝ) 0, f x ≠ signStep x) ∨
      (∀ x ∈ Ioo (0 : ℝ) 1, f x ≠ signStep x) := by
    by_contra! h
    obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := h
    have hxf : f x = -1 := by simpa [signStep, hx.2] using hfx
    have hyf : f y = 1 := by simpa [signStep, not_lt.mpr hy.1.le] using hfy
    have hxy : x ≤ y := le_trans hx.2.le hy.1.le
    have hv := intermediate_value_Icc hxy hf.continuousOn
    have hz : (0 : ℝ) ∈ f '' Icc x y := by
      apply hv
      rw [hxf, hyf]
      norm_num
    obtain ⟨z, _, hz⟩ := hz
    exact hne z hz
  constructor
  · intro x
    simp only [signStep]
    split <;> norm_num
  · rcases hsep with hl | hr
    · have hsub : Ioo (-1 : ℝ) 0 ⊆ {x | f x ≠ signStep x} := hl
      have hm := measure_mono (μ := volume) hsub
      simpa using hm
    · have hsub : Ioo (0 : ℝ) 1 ⊆ {x | f x ≠ signStep x} := hr
      have hm := measure_mono (μ := volume) hsub
      simpa using hm