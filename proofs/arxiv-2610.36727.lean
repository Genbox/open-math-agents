import OMAStatements.S_arxiv_2610_36727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_36727.main := by
  intro K _ _ a
  exact FiniteField.pow_card a