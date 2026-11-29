import OMAStatements.S_arxiv_2611_25741
import Mathlib

open Finset OMA.S_arxiv_2611_25741

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25741.main := by
  intro n C D hn hC hD hCD
  have h : ((C ∪ D).card : ℤ) + ((C ∩ D).card : ℤ) = (C.card : ℤ) + D.card := by
    exact_mod_cast Finset.card_union_add_card_inter C D
  simp only [rank]
  omega