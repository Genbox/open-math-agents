import OMAStatements.S_mo_209080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209080.main := by
  intro ι inst d
  constructor
  · intro h
    let i₀ : ι := Classical.choice inst
    refine ⟨|d i₀|, abs_nonneg _, ?_⟩
    intro i
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa only [sq_abs] using h i i₀
  · rintro ⟨r, hr, h⟩ i j
    rcases h i with hi | hi <;> rcases h j with hj | hj <;> simp [hi,hj]