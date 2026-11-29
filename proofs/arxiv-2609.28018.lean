import OMAStatements.S_arxiv_2609_28018
import Mathlib
open OMA.S_arxiv_2609_28018

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28018.main := by
  intro u n k
  induction k with
  | zero => simp [pellSeq]; ring
  | succ k ih =>
    have h : pellSeq u n (k+2) = 2*(2*n+1)*pellSeq u n (k+1)-pellSeq u n k := by rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    rw [h]
    linear_combination ih