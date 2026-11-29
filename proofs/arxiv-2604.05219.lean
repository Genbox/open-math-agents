import OMAStatements.S_arxiv_2604_05219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_05219.main := by
  intro n owned moves howned hnodup hmem
  have hle : moves.toFinset.card ≤ owned.card := by
    apply Finset.card_le_card
    intro x hx
    exact hmem x (List.mem_toFinset.mp hx)
  rw [List.toFinset_card_of_nodup hnodup] at hle
  omega