import OMAStatements.S_arxiv_2610_16764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_16764.main := by
  intro X instT instD s hs
  exact hs.finite ⟨inferInstance⟩