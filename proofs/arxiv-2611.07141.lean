import OMAStatements.S_arxiv_2611_07141
import Mathlib
open OMA.S_arxiv_2611_07141

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_07141.main := by
  intro k hk n
  induction n with
  | zero => simp [fibk]
  | succ n ih =>
    change (k*fibk k (n+1)+fibk k n)^2 - k*fibk k (n+1)*(k*fibk k (n+1)+fibk k n) - fibk k (n+1)^2 = (-1 : ℤ)^(n+1)
    simp only [pow_succ, pow_zero, one_mul] at *
    nlinarith [ih]