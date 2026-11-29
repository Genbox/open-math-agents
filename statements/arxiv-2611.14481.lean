import Mathlib

open scoped BigOperators

/-!
# Folding a triple density along a finite quotient

Source: https://arxiv.org/abs/2611.14481, Lemma 2.1, Abhishek Shankar.

This is the pointwise domination in the first conclusion of Lemma 2.1
for finite abelian groups. The folded triple density uses normalized
counting on each pair of fibres. It is bounded by the common fibre
size times the triple density of the fibre averages.
-/

namespace OMA.S_arxiv_2611_14481

def fibre {H G : Type} [Fintype H] [AddCommGroup H] [AddCommGroup G] [DecidableEq G]
    (q : H →+ G) (u : G) : Finset H :=
  Finset.univ.filter (fun x => q x = u)

noncomputable def fibreAverage {H G : Type} [Fintype H] [AddCommGroup H] [AddCommGroup G]
    [DecidableEq G] (q : H →+ G) (f : H → ℝ) (u : G) : ℝ :=
  (∑ x ∈ fibre q u, f x) / (fibre q u).card

noncomputable def foldedTriple {H G : Type} [Fintype H] [AddCommGroup H] [AddCommGroup G]
    [DecidableEq G] (q : H →+ G) (f : H → ℝ) (u v : G) : ℝ :=
  (∑ x ∈ fibre q u, ∑ y ∈ fibre q v, f x * f y * f (x-y)) /
    ((fibre q u).card * (fibre q v).card : ℝ)

theorem main : ∀ (H G : Type) [Fintype H] [AddCommGroup H] [AddCommGroup G] [DecidableEq G]
    (q : H →+ G) (p : ℕ), 0 < p → (∀ u, (fibre q u).card = p) →
    ∀ (f : H → ℝ), (∀ x, 0 ≤ f x) → ∀ u v : G,
      foldedTriple q f u v ≤
        (p : ℝ) * fibreAverage q f u * fibreAverage q f v * fibreAverage q f (u-v) := by
  sorry

end OMA.S_arxiv_2611_14481