import Mathlib

/-!
# A fourth-root instability threshold
Source: https://arxiv.org/abs/2611.31985, Section 2.2, equation (2.7)
Author: Yuelong Li
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The threshold comparison following the characteristic equation is
formalized: the real part's factor is positive exactly when the nonnegative
gain exceeds four. The fourth root is written as two square roots.
-/

namespace OMA.S_arxiv_2611_31985

theorem main :
  ∀ G : ℝ, 0 ≤ G →
    (0 < Real.sqrt (Real.sqrt G) / Real.sqrt 2 - 1 ↔ 4 < G) := by
  sorry

end OMA.S_arxiv_2611_31985