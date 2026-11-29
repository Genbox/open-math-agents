import OMAStatements.S_arxiv_2607_17860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17860.main := by
  intro R inst a b c h
  dsimp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination h | linear_combination -h | ring