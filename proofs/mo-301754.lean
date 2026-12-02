import OMAStatements.S_mo_301754
import Mathlib

open OMA.S_mo_301754

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have hd : 0 < 1+a := by linarith
  by_cases hfg : 0 ≤ f+g
  · simp only [hfg, ↓reduceIte]
    constructor
    · intro h
      by_cases hw : 0 ≤ g+w
      · rw [max_eq_right hw] at h
        apply (eq_div_iff (ne_of_gt hd)).2
        nlinarith
      · rw [max_eq_left (le_of_not_ge hw)] at h
        have : f+g = 0 := by nlinarith
        apply (eq_div_iff (ne_of_gt hd)).2
        nlinarith
    · intro hw
      rw [hw]
      have hs : 0 ≤ g+(f-a*g)/(1+a) := by
        have heq : g+(f-a*g)/(1+a) = (f+g)/(1+a) := by
          field_simp
          <;> ring
        rw [heq]
        exact div_nonneg hfg (le_of_lt hd)
      rw [max_eq_right hs]
      field_simp
      <;> ring
  · simp only [hfg, ↓reduceIte]
    constructor
    · intro h
      by_cases hw : 0 ≤ g+w
      · rw [max_eq_right hw] at h
        nlinarith [mul_nonneg ha hw]
      · rw [max_eq_left (le_of_not_ge hw)] at h
        simpa using h
    · intro hw
      have hneg : g+f ≤ 0 := by linarith
      rw [hw, max_eq_left hneg]
      ring