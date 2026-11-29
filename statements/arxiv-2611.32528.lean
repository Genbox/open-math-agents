import Mathlib

/-!
# Distances between the closed neighborhoods of an edge

Source: https://arxiv.org/abs/2611.32528, Lemma 2, by Giorgio Micaletto.

Across the two closed neighborhoods of an edge, distinct vertices
are at distance at most two unless both are exclusive to their sides.
For an exclusive pair, adjacency gives distance one, a common
neighbor without adjacency gives distance two, and the remaining
case has distance three.
-/

namespace OMA.S_arxiv_2611_32528

def ClosedNeighbor {V : Type} (G : SimpleGraph V) (a x : V) : Prop :=
  x = a ∨ G.Adj a x

def Exclusive {V : Type} (G : SimpleGraph V) (a b x : V) : Prop :=
  ClosedNeighbor G a x ∧ ¬ ClosedNeighbor G b x

theorem main :
    ∀ (V : Type) (G : SimpleGraph V) (i j x y : V),
      G.Adj i j → ClosedNeighbor G i x → ClosedNeighbor G j y → x ≠ y →
      (¬ (Exclusive G i j x ∧ Exclusive G j i y) → G.edist x y ≤ 2) ∧
      (Exclusive G i j x → Exclusive G j i y →
        (G.edist x y = 1 ↔ G.Adj x y) ∧
        (G.edist x y = 2 ↔ ¬ G.Adj x y ∧ (G.commonNeighbors x y).Nonempty) ∧
        (G.edist x y = 3 ↔ ¬ G.Adj x y ∧ G.commonNeighbors x y = ∅)) := by
  sorry

end OMA.S_arxiv_2611_32528