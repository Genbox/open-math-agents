import OMAStatements.S_mo_259479

open OMA.S_mo_259479

theorem OMA.solution : type_of% @OMA.S_mo_259479.main := by
  intro A hA
  have hb : quotients A ⊆ Set.Icc (1/2:ℝ) 2 := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hx := hA hx
    have hy := hA hy
    have hp : 0 < 1+y := by linarith [hy.1]
    constructor
    · apply (le_div_iff₀ hp).2
      linarith [hx.1, hy.2]
    · apply (div_le_iff₀ hp).2
      linarith [hx.2, hy.1]
  calc
    MeasureTheory.volume (quotients A) ≤ MeasureTheory.volume (Set.Icc (1/2:ℝ) 2) := MeasureTheory.measure_mono hb
    _ = ENNReal.ofReal (3/2) := by rw [Real.volume_Icc]; norm_num