import OMAStatements.S_mo_145852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  constructor
  · intro i
    simp [one_div, ne_of_gt (hx i)]
  · constructor
    · intro h i
      have hi := h i
      have ht : (1:ℝ) ≤ 1/x i := by linarith
      have := (le_div_iff₀ (hx i)).mp ht
      linarith
    · intro h i
      have ht : (1:ℝ) ≤ 1/x i := (le_div_iff₀ (hx i)).2 (by simpa using h i)
      linarith