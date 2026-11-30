import Mathlib

/-!
# Leaves and branching degrees of a tree

Source: https://arxiv.org/abs/2611.19473, Lemma 2.1, Patrick Nyadjo Fonga.

The number of leaves equals two plus the sum of excess degrees at branch vertices.
-/

namespace OMA.S_arxiv_2611_19473

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsTree → 2 ≤ Fintype.card V →
    ((Finset.univ.filter (fun v => G.degree v = 1)).card : ℤ) =
      2 + ∑ v ∈ Finset.univ.filter (fun v => 3 ≤ G.degree v), ((G.degree v : ℤ) - 2) := by
  sorry

end OMA.S_arxiv_2611_19473