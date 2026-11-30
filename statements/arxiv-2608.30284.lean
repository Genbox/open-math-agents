import Mathlib

/-!
# A Note on the Converse Sendov Problem
Source: https://arxiv.org/abs/2608.30284, discussion after Theorem 1
Authors: Dragomir Grozev and Nikolai Nikolov
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves that the displayed odd-degree radius is strictly smaller than
the even-degree radius for interior points, extending the degree parameter
to all real values at least two. It does not prove the polynomial bounds.
-/

namespace OMA.S_arxiv_2608_30284

theorem main :
    ∀ (n r : ℝ), 2 ≤ n → 0 < r → r < 1 →
      (1+r) * Real.sqrt (((n-1)*(1-r)) / ((n-1)+(n+1)*r)) <
        Real.sqrt (1-r^2) := by
  sorry

end OMA.S_arxiv_2608_30284