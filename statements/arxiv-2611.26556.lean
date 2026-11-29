import Mathlib

/-!
# Low-degree vertices in graphs with no bounded-degree cut

Source: https://arxiv.org/abs/2611.26556v1, Lemma 5.
Authors: Anna Neopryatnaya, Vladimir Verdenko, and Vsevolod Voronov.

If a simple graph on at least two vertices admits no partition into two
nonempty parts with at most $d$ crossing edges incident to each vertex,
its minimum degree is at least $d+1$. For $d \ge 3$ the degree-$d+1$
vertices are independent, and a degree-$d+2$ vertex has at most one
degree-$d+1$ neighbor.
-/

namespace OMA.S_arxiv_2611_26556

def HasCut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∃ A : Finset V, A.Nonempty ∧ A ≠ Finset.univ ∧
    (∀ v ∈ A, ((G.neighborFinset v) \ A).card ≤ d) ∧
    (∀ v ∉ A, ((G.neighborFinset v) ∩ A).card ≤ d)

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : ℕ),
      2 ≤ Fintype.card V → 3 ≤ d → ¬ HasCut G d →
      (∀ v, d + 1 ≤ G.degree v) ∧
      (∀ u v, G.degree u = d + 1 → G.degree v = d + 1 → ¬ G.Adj u v) ∧
      (∀ v, G.degree v = d + 2 →
        ((G.neighborFinset v).filter fun u => G.degree u = d + 1).card ≤ 1) := by
  sorry

end OMA.S_arxiv_2611_26556