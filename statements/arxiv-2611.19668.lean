import Mathlib

/-!
# Simultaneous prescribed compositions
Max A. Alekseyev, Lemma 2.1, positivity criterion: given endomaps
`a b c d`, there is a map `u` with `a ∘ u = b` and `u ∘ c = d`
exactly when the kernel of `c` refines that of `d`, `a ∘ d = b ∘ c`,
and the image of `b` lies in the image of `a`. The cardinality formulas
in the same lemma are not included. The criterion holds for any set.
Source: https://arxiv.org/abs/2611.19668, Lemma 2.1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2611_19668

theorem main : ∀ (X : Type*) (a b c d : X → X),
    (∃ u : X → X, (∀ x, a (u x) = b x) ∧ (∀ x, u (c x) = d x)) ↔
    ((∀ x y, c x = c y → d x = d y) ∧ (∀ x, a (d x) = b (c x)) ∧
      ∀ x, ∃ y, a y = b x) := by sorry
end OMA.S_arxiv_2611_19668