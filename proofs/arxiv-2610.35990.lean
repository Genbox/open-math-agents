import OMAStatements.S_arxiv_2610_35990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_35990.main := by
  intro p q hp hq hp2 hq2 hpq
  exact legendreSym.quadratic_reciprocity hp2 hq2 hpq