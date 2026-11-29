import Mathlib

/-!
# Common neighbors in graph coverings

Source: https://arxiv.org/abs/2611.32436, Lemma 6.1.
Authors: G. A. Glinskikh and L. Yu. Tsiovkina.

If any two distinct vertices of the base graph have at most one common
neighbor, the same holds in the covering graph. Distinct vertices with the
same image have no common neighbor, and the covering graph has no 4-cycles.
A graph covering is represented by a map that is bijective on each neighborhood.
-/

namespace OMA.S_arxiv_2611_32436

def AtMostOneCommon {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).Subsingleton

theorem main :
    ∀ {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) (π : V → W),
    (∀ a, Set.BijOn π (H.neighborSet a) (G.neighborSet (π a))) →
    AtMostOneCommon G →
    AtMostOneCommon H ∧
    (∀ ⦃a b⦄, a ≠ b → π a = π b → H.neighborSet a ∩ H.neighborSet b = ∅) ∧
    (∀ (a : V) (p : H.Walk a a), p.IsCycle → p.length ≠ 4) := by
  sorry

end OMA.S_arxiv_2611_32436