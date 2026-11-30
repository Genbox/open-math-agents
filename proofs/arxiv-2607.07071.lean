import OMAStatements.S_arxiv_2607_07071
import Mathlib

open OMA.S_arxiv_2607_07071

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_07071.main := by
  intro x y
  have h : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold P nineSquares
  nlinarith [sq_nonneg (Real.sqrt 3)]