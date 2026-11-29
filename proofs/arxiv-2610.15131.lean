import OMAStatements.S_arxiv_2610_15131
import Mathlib

open OMA.S_arxiv_2610_15131

private lemma closed_form (a b : ℤ) (n : ℕ) :
    g a b n = a + (b - a) * n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [g]
  | one => simp [g]
  | more n ih₀ ih₁ =>
    simp only [g, ih₀, ih₁, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15131.main := by
  intro a b k n
  simp only [closed_form, Nat.cast_mul]
  ring