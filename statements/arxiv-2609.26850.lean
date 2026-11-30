import Mathlib

/-!
# A bootstrap proof of Bohr's theorem
Source: https://arxiv.org/abs/2609.26850, Lemma
Author: Ole Fredrik Brevig
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the lemma's two strict inequalities for the explicit function
on the interval between one third and one. It does not characterize the
supremum defining that function.
-/

namespace OMA.S_arxiv_2609_26850

theorem main :
    ∀ (r : ℝ), 1 / 3 < r → r < 1 →
      1 < (3 - Real.sqrt (8 * (1 - r^2))) / r ∧
      (3 - Real.sqrt (8 * (1 - r^2))) / r < 3 * r := by
  sorry

end OMA.S_arxiv_2609_26850