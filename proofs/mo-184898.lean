import OMAStatements.S_mo_184898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x,h⟩
    refine ⟨-x, ?_⟩
    nlinarith
  · rintro ⟨x,h⟩
    refine ⟨-x, ?_⟩
    rw [h]
    ring