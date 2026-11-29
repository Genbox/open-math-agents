import Mathlib

/-!
# Metric Dimension is NP-complete on Graphs of Treewidth Two

Source: https://arxiv.org/abs/2610.21133, Lemma 2.3.
Author: Tristan Benoit.

On a finite simple graph, an integer labeling that is zero at a root, changes by at most one along edges, and has a neighbor one lower at every other vertex certifies both connectivity and all distances from the root.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_21133

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (o : V) (f : V → ℤ),
    f o = 0 → (∀ x y, G.Adj x y → |f x - f y| ≤ 1) →
    (∀ x, x ≠ o → ∃ y, G.Adj x y ∧ f y = f x - 1) →
    G.Connected ∧ ∀ x, f x = (G.dist o x : ℤ) := by
  sorry

end OMA.S_arxiv_2610_21133