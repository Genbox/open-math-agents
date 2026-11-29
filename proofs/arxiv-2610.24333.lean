import OMAStatements.S_arxiv_2610_24333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_24333.main := by
  intro R _ x n
  have hg := geom_sum_mul x (n+1)
  simp only [pow_succ, Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination -hg