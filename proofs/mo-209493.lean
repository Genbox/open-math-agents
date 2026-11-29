import OMAStatements.S_mo_209493
import Mathlib

open OMA.S_mo_209493

theorem OMA.solution : type_of% @OMA.S_mo_209493.main := by
  intro S T
  have hS2 : S ^ 2 = -1 := by
    simp only [S]; decide +kernel
  have h : S.det = 1 ∧ T.det = 1 ∧ S ^ 2 = (S * T) ^ 3 ∧ (S ^ 2) ^ 2 = 1 := by
    simp only [S, T]; decide +kernel
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
  intro M
  rw [hS2]; simp
