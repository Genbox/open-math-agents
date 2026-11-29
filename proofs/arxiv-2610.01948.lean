import OMAStatements.S_arxiv_2610_01948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01948.main := by
  intro R _ n k U V
  have hd := Matrix.det_one_add_mul_comm U V
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hd]
  · exact hd