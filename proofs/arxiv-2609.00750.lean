import OMAStatements.S_arxiv_2609_00750
import Mathlib

open OMA.S_arxiv_2609_00750

private theorem invariant (n : ℕ) (rho eps y : ℝ) (k : ℕ) :
    constraint n rho eps 1 y k = constraint n rho 0 1 y k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => simp only [constraint]; ring
  | more k h0 h1 =>
    simp only [constraint]
    rw [h0, h1]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00750.main := by
  intro n rho eps y
  exact invariant n rho eps y n