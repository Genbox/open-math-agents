import OMAStatements.S_mo_349758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349758.main := by
  intro n k
  constructor
  · rintro ⟨c,hc⟩
    simpa using Fintype.card_le_of_injective c hc
  · intro h
    exact ⟨Fin.castLE h, Fin.castLE_injective h⟩