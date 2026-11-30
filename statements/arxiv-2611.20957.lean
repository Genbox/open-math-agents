import Mathlib

/-!
# Exactness of a fixed-size clique formulation

Source: https://arxiv.org/abs/2611.20957, Proposition 2.1.
Authors: Aida Abiad, Julian Golak, and Arne Schulz.

For a positive target size, the feasible binary vertex selections and their
continuous activation variable are exactly the empty selection with activation
zero and the cliques of the target size with activation one. The objective-value
consequence is omitted.
-/

namespace OMA.S_arxiv_2611_20957

noncomputable def selectedNeighbors {V : Type*} (G : SimpleGraph V)
    (C : Finset V) (i : V) : Finset V := by
  classical
  exact C.filter (G.Adj i)

theorem main : ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Finset V)
    (q : ℕ) (z : ℝ), 1 ≤ q →
    ((0 ≤ z ∧ z ≤ 1 ∧ (C.card : ℝ) = q * z ∧
      ∀ i ∈ C, q - 1 ≤ (selectedNeighbors G C i).card) ↔
     (C = ∅ ∧ z = 0) ∨ (C.card = q ∧ z = 1 ∧ G.IsClique C)) := by
  sorry

end OMA.S_arxiv_2611_20957