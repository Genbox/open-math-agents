import Mathlib

/-!
# A fractional matching that saturates one side

Source: https://arxiv.org/abs/2611.34537, Lemma 3.1, by Giovanni Rossi.

For a finite bipartite graph, nonnegative edge weights with left sums one
and right sums at most one imply a matching saturating the left side.
-/

namespace OMA.S_arxiv_2611_34537

/-- Edge weights extended by zero to pairs that are not edges. -/
def FractionalMatching {X Y : Type} [Fintype X] [Fintype Y]
    (edge : X → Y → Prop) (weight : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ weight x y) ∧
  (∀ x y, ¬ edge x y → weight x y = 0) ∧
  (∀ x, ∑ y, weight x y = 1) ∧
  ∀ y, ∑ x, weight x y ≤ 1

theorem main :
    ∀ (X Y : Type) [Fintype X] [Fintype Y] (edge : X → Y → Prop)
      (weight : X → Y → ℝ), FractionalMatching edge weight →
      ∃ f : X → Y, Function.Injective f ∧ ∀ x, edge x (f x) := by
  sorry

end OMA.S_arxiv_2611_34537