import Mathlib

/-!
# Termination of finite constraint generation

Source: https://arxiv.org/abs/2611.28936, Proposition 6.1.
Authors: Sergi Sanjuan, Enrique A. Sánchez Pérez, and Roger Arnau.

If each restricted problem is solved exactly and every nonterminal step adds
at least one new constraint, a finite constraint-generation procedure reaches
a feasible global minimizer. The objective and individual constraints are
arbitrary, and termination occurs within the number of available constraints.
-/

namespace OMA.S_arxiv_2611_28936

theorem main : ∀ {I X : Type*} [DecidableEq I] (P : Finset I) (A : ℕ → Finset I)
    (x : ℕ → X) (feasible : I → X → Prop) (cost : X → ℝ),
    (∀ m, A m ⊆ P) →
    (∀ m i, i ∈ A m → feasible i (x m)) →
    (∀ m y, (∀ i, i ∈ A m → feasible i y) → cost (x m) ≤ cost y) →
    (∀ m, (∃ i, i ∈ P ∧ ¬feasible i (x m)) → A m ⊂ A (m + 1)) →
    ∃ m ≤ P.card, (∀ i, i ∈ P → feasible i (x m)) ∧
      ∀ y, (∀ i, i ∈ P → feasible i y) → cost (x m) ≤ cost y := by
  sorry

end OMA.S_arxiv_2611_28936