import Mathlib

/-!
# The Fermat--Torricelli problem under isosceles orthogonality-type conditions
Source: https://arxiv.org/abs/2611.13648, Lemma 3
Authors: Zhiyao Fang and Qi Liu
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

For three vectors with zero sum, one side has at least three halves the norm
of its opposite vertex. The nonzero assumptions are unnecessary here.
-/

namespace OMA.S_arxiv_2611_13648

theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y z : E), x + y + z = 0 →
      3 * ‖z‖ ≤ 2 * ‖x - y‖ ∨
      3 * ‖x‖ ≤ 2 * ‖y - z‖ ∨
      3 * ‖y‖ ≤ 2 * ‖z - x‖ := by
  sorry

end OMA.S_arxiv_2611_13648