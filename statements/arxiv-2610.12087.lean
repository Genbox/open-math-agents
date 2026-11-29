import Mathlib

/-!
# Group maps on initial intervals

Source: https://arxiv.org/abs/2610.12087, Lemma 1
Author: John M. Campbell.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

A group map on a positive initial interval sends 1 to the identity, and the
images of two positive integers commute whenever their product remains in
the interval. The conclusion also holds without injectivity or finiteness.
-/
namespace OMA.S_arxiv_2610_12087

theorem main : ∀ (G : Type*) [Group G] (k : ℕ) (f : ℕ → G), 1 ≤ k →
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a*b ≤ k → f (a*b) = f a * f b) →
    f 1 = 1 ∧ ∀ a b, 1 ≤ a → 1 ≤ b → a*b ≤ k →
      f a * f b = f b * f a ∧ f b * f a = f (a*b) := by
  sorry
end OMA.S_arxiv_2610_12087