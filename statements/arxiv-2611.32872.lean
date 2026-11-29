import Mathlib

/-!
# Expansion of the residual of a tournament extension

Source: https://arxiv.org/abs/2611.32872, Lemma 2.
Authors: Romain Bourneuf, Pierre Charbit, Samuel Coulomb, and Stéphan Thomassé.

When an oriented graph G is extended to a tournament H, the residual family
has total out-boundary size at most that of H. Relations encode closed
out-neighborhoods, so they include the diagonal. The total expansion is
the number of ordered pairs consisting of a vertex and a vertex in the
out-boundary of its family member.
-/

namespace OMA.S_arxiv_2611_32872

def residual {V : Type} (G H : V → V → Prop) (v y : V) : Prop :=
  ∀ u, G u v → H u y

def BoundaryPair {V : Type} (G F : V → V → Prop) (p : V × V) : Prop :=
  ¬ F p.1 p.2 ∧ ∃ z, F p.1 z ∧ G z p.2

noncomputable def expansionPairs {V : Type} [Fintype V] (G F : V → V → Prop) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter (BoundaryPair G F)

theorem main :
    ∀ {V : Type} [Fintype V] (G H : V → V → Prop),
    (∀ v, G v v) →
    (∀ ⦃a b⦄, G a b → H a b) →
    (∀ ⦃a b⦄, H a b → H b a → a = b) →
    (∀ a b, H a b ∨ H b a) →
    (expansionPairs G (residual G H)).card ≤ (expansionPairs G H).card := by
  sorry

end OMA.S_arxiv_2611_32872