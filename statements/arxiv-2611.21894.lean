import Mathlib

/-!
# Orbit-counting lemma

Source: https://arxiv.org/abs/2611.21894, Lemma 1.1, Scott Harper.
For a finite group acting on a finite set, the sum of the numbers of fixed
points equals the number of orbits multiplied by the group order. This is the
integer form of the orbit-counting formula in the paper, stated for arbitrary
finite group actions; the paper states it for permutation groups.
-/

namespace OMA.S_arxiv_2611_21894

open scoped BigOperators

theorem main : ∀ (G X : Type) [Group G] [Fintype G] [Fintype X] [MulAction G X],
    (∑ g : G, Nat.card (MulAction.fixedBy X g)) =
      Nat.card (Quotient (MulAction.orbitRel G X)) * Nat.card G := by
  sorry

end OMA.S_arxiv_2611_21894