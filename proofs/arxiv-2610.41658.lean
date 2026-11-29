import OMAStatements.S_arxiv_2610_41658
import Mathlib
open OMA.S_arxiv_2610_41658

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41658.main := by
  intro p hp j k
  induction j with
  | zero => simp [seq]
  | succ j ih =>
    have h1 : seq p (j+k+2) = p*seq p (j+k+1)+seq p (j+k) := by rfl
    have h2 : seq p (j+2) = p*seq p (j+1)+seq p j := by rfl
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.reduceAdd, pow_succ] at *
    linear_combination -ih + seq p (k+(j+1))*h2 - seq p (j+1)*h1