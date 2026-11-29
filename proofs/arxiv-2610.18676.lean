import OMAStatements.S_arxiv_2610_18676
import Mathlib
open OMA.S_arxiv_2610_18676

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_18676.main := by
  intro G inst a b c d
  simp only [core]
  abel