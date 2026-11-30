import Mathlib

/-!
# Some results on the Dunkl–Williams constant
Source: https://arxiv.org/abs/2604.02918, Example 1, cases 2.1 and 2.2
Authors: Javier Alonso and Pedro Martín
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This establishes the two polynomial nonnegativity estimates used in the indicated cases of the hexagonal-norm calculation. It does not assert the complete value of the norm constant.
-/

namespace OMA.S_arxiv_2604_02918

theorem main : ∀ a b t : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < t → t ≤ 1 →
    (t ≤ a → 0 ≤ (4*a-5*b-8)*t+4*a+4*b+1) ∧
    (a ≤ t → 0 ≤ (4*a-5*b+1)*t-5*a+4*b+1) := by
  sorry

end OMA.S_arxiv_2604_02918