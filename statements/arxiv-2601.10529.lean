import Mathlib

/-!
# Three realization problems about univariate polynomials
Source: https://arxiv.org/abs/2601.10529, Proposition 4
Author: Vladimir Petrov Kostov
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

We formalize the equivalent parameter inequalities for the middle coefficient in the quartic sign-pattern discussion. The geometric and transversality assertions are not covered.
-/

namespace OMA.S_arxiv_2601_10529

theorem main : ∀ r h : ℝ, 0 < r → r < h →
    (h^2 - 4*r*h + r^2 < 0 ↔ h < (2 + Real.sqrt 3)*r) := by
  sorry

end OMA.S_arxiv_2601_10529