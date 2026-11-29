import Mathlib

/-!
# A note on symmetric midpoint algebras, or scales

Source: https://arxiv.org/abs/2607.20931, Proposition 1.5
Author: Wataru Tanizaki.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The zero element is the unique fixed point of negation in a scale. The
statement uses only the scale axioms needed for this proposition.
-/
namespace OMA.S_arxiv_2607_20931

theorem main : ∀ (S : Type) (mid : S → S → S) (neg : S → S) (zero : S),
    (∀ x, mid x x = x) →
    (∀ x, mid x (neg x) = zero ∧ mid (neg x) x = zero) →
    (∀ x y, neg (mid x y) = mid (neg x) (neg y)) →
    (∀ x, neg (neg x) = x) →
    ∀ x, neg x = x ↔ x = zero := by
  sorry
end OMA.S_arxiv_2607_20931