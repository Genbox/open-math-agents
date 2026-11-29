import Mathlib

/-!
# Rank of the unsigned incidence matrix of a connected multigraph

Source: https://arxiv.org/abs/2611.29848, Lemma 3.1.
Author: Armando Rodado Amaris.

For a connected graph, allowing loops and parallel edges, the unsigned
vertex-edge incidence matrix has full row rank if there is a loop or an
odd cycle and rank one less than the vertex count if the graph is bipartite.
A loop contributes twice at its vertex. The odd-cycle case is expressed
using an odd closed walk, which also covers loops.
-/

namespace OMA.S_arxiv_2611_29848

structure MultiGraph (V E : Type) where
  first : E → V
  last : E → V

def MultiGraph.Adj {V E : Type} (G : MultiGraph V E) (u v : V) : Prop :=
  ∃ e, (G.first e = u ∧ G.last e = v) ∨ (G.first e = v ∧ G.last e = u)

def WalkOfLength {V E : Type} (G : MultiGraph V E) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, G.Adj u w ∧ WalkOfLength G n w v

noncomputable def incidence {V E : Type} [DecidableEq V]
    (G : MultiGraph V E) : Matrix V E ℝ :=
  fun v e => (if v = G.first e then 1 else 0) + (if v = G.last e then 1 else 0)

theorem main :
    ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty V]
      [DecidableEq V] (G : MultiGraph V E),
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    ((∃ u n, Odd n ∧ WalkOfLength G n u u) →
      (incidence G).rank = Fintype.card V) ∧
    ((∃ color : V → Bool, ∀ e, color (G.first e) ≠ color (G.last e)) →
      (incidence G).rank = Fintype.card V - 1) := by
  sorry

end OMA.S_arxiv_2611_29848