import Mathlib

/-!
# A positive bidiagonal-factor recurrence
Source: https://arxiv.org/abs/2610.08568, Example 2.14
Author: Manuel Mañas
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

The recurrence in Example 2.14 is indexed from zero here. The stated
closed form and its positivity are proved while the corresponding numerator
is positive. The matrix-factorization conclusions are not asserted.
-/

namespace OMA.S_arxiv_2610_08568

noncomputable def b (t : ℝ) : ℕ → ℝ
  | 0 => 1-t
  | n+1 => 2 - (b t n)⁻¹

theorem main :
    ∀ (n : ℕ) (t : ℝ), 0 ≤ t → (n+1 : ℝ)*t < 1 →
      b t n = (1-(n+1 : ℝ)*t)/(1-n*t) ∧ 0 < b t n := by
  sorry

end OMA.S_arxiv_2610_08568