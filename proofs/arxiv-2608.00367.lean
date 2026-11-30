import OMAStatements.S_arxiv_2608_00367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_00367.main := by
  intro F inst m n X Y
  exact Matrix.det_one_add_mul_comm X Y