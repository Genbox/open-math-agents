import OMAStatements.S_mo_309815
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309815.main := by
  intro x y z
  constructor
  · rintro ⟨h, h1, h2⟩
    omega
  · rintro ⟨rfl, rfl, rfl⟩
    omega
