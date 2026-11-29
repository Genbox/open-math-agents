import Mathlib

/-!
# Degree-respecting labellings with ordered neighbour sums

Source: https://arxiv.org/abs/2611.34269, Theorem 1 and Corollary 2 (Toshio Ishikawa and Tomoki Uda).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Let `G` be a finite simple graph on `n` vertices. A labelling is a bijection `f : V → {0, …, n - 1}`.
It is degree-respecting if a vertex of larger degree receives a smaller label. For a strictly
increasing weight function `c : {0, …, n - 1} → ℝ`, the equal-degree neighbour-sum condition says:
if `v, w` have the same degree and `f w < f v`, then the neighbour sum
`∑_{u ~ v} c (f u)` is at most `∑_{u ~ w} c (f u)`.

Theorem 1: for every finite simple graph (connected or not, no degree bound) and every strictly
increasing `c` there is a labelling satisfying both conditions. Corollary 2 is the case `c i = 2 ^ i`
(the row values of the adjacency matrix read as binary integers). Both are stated in `main`.
-/

namespace OMA.S_arxiv_2611_34269

/-- Theorem 1 (strictly increasing weights) and Corollary 2 (powers of two). -/
theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : Fin (Fintype.card V) → ℝ), StrictMono c →
      ∃ f : V ≃ Fin (Fintype.card V),
        (∀ v w, G.degree v < G.degree w → f w < f v) ∧
        (∀ v w, G.degree v = G.degree w → f w < f v →
          ∑ u ∈ G.neighborFinset v, c (f u) ≤ ∑ u ∈ G.neighborFinset w, c (f u))) ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∃ f : V ≃ Fin (Fintype.card V),
        (∀ v w, G.degree v < G.degree w → f w < f v) ∧
        (∀ v w, G.degree v = G.degree w → f w < f v →
          ∑ u ∈ G.neighborFinset v, 2 ^ (f u : ℕ) ≤ ∑ u ∈ G.neighborFinset w, 2 ^ (f u : ℕ))) := by
  sorry

end OMA.S_arxiv_2611_34269
