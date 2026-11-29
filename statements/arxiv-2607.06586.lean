import Mathlib

/-!
# Four squares from three real polynomials

Source: https://arxiv.org/abs/2607.06586, Lemma 3.1
Author: Ana Jurasi.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For u ≠ v and D > 0, the polynomial 1 + D(Y-u)(Y-v) is the square of
an affine polynomial exactly when D = 4/(v-u)². The explicit square from
(3.1) is included. Equality of polynomials is expressed pointwise.
-/
namespace OMA.S_arxiv_2607_06586

theorem main : ∀ u v D : ℝ, u ≠ v → 0 < D →
    ((∃ a b : ℝ, ∀ Y : ℝ, 1+D*(Y-u)*(Y-v) = (a*Y+b)^2) ↔ D = 4/(v-u)^2) ∧
    (∀ Y : ℝ, 1+(4/(v-u)^2)*(Y-u)*(Y-v) = ((2*Y-u-v)/(v-u))^2) := by
  sorry
end OMA.S_arxiv_2607_06586