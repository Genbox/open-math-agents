import OMAStatements.S_arxiv_2609_28649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28649.main := by
  intro X h0 h1 rec n hn
  have aux : ∀ m : ℕ, 0 < X (m+1) ∧ 3 * X (m+1) ≤ X (m+2) := by
    intro m
    induction m with
    | zero =>
      have h := rec 0
      constructor
      · simpa using (show 0 < X 1 by omega)
      · nlinarith [sq_nonneg (X 1 - 2)]
    | succ m ih =>
      simp only [Nat.add_assoc, Nat.reduceAdd] at ih ⊢
      have h := rec (m+1)
      simp only [Nat.add_assoc, Nat.reduceAdd] at h
      have hnneg : 0 ≤ X 1 - 2 := by omega
      have hmpos : 0 ≤ X (m+2) := by omega
      have hm := mul_nonneg hnneg hmpos
      constructor
      · omega
      · nlinarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa [Nat.add_assoc] using (aux m).2