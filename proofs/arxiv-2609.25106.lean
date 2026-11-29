import OMAStatements.S_arxiv_2609_25106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_25106.main := by
  intro n
  have h : Nat.fib (n+2) = (∑ j ∈ Finset.range (n+1), Nat.fib j) + 1 := by
    simpa [Nat.add_assoc] using Nat.fib_succ_eq_succ_sum (n+1)
  omega