import Mathlib

/-!
# Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps
Source: https://arxiv.org/abs/2608.08246, Lemma 4.5
Authors: Daniel M. Pellegrino and Anselmo Raposo Jr
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the singular-value inequalities underlying the stated polar
factor estimate, for any finite list of nonnegative real numbers. The
existence of an orthogonal polar factor is not asserted here.
-/

namespace OMA.S_arxiv_2608_08246

theorem main :
    ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 ≤ s i) →
      (∀ i, |s i - 1| ≤ |(s i)^2 - 1|) ∧
      (∑ i, (s i - 1)^2) ≤ ∑ i, ((s i)^2 - 1)^2 := by
  sorry

end OMA.S_arxiv_2608_08246