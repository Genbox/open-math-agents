import Mathlib

/-!
# Bounds for a spectral cubic
Source: https://arxiv.org/abs/2611.35815, Lemma 3.1(ii)
Authors: Chuling Zhang, Xiying Yuan
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the interval bounds and uniqueness of a positive root of the
cubic. It does not identify the root with a graph eigenvalue.
-/

namespace OMA.S_arxiv_2611_35815

theorem main :
    ∀ (d t : ℝ), 4 ≤ d → 0 < t →
      t^3 - (d-3)*t^2 - (2*d-4)*t - 2 = 0 → d-2 < t ∧ t < d-1 ∧
      ∀ u : ℝ, 0 < u → u^3 - (d-3)*u^2 - (2*d-4)*u - 2 = 0 → u = t := by
  sorry

end OMA.S_arxiv_2611_35815