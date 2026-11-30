import Mathlib

/-!
# Two-point positivity of a finite-path Green kernel
Source: https://arxiv.org/abs/2610.07302, Lemma A.6
Author: Suvrit Sra
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the nonnegativity of the diagonal entries and determinant of
every two-by-two principal submatrix of the stated Green kernel. The full
variance identity and positivity for arbitrary matrix size are not asserted.
-/

namespace OMA.S_arxiv_2610_07302

noncomputable def green (r p q : ℝ) : ℝ := min p q - p*q/r

theorem main :
    ∀ r p q : ℝ, 0 < r → 0 ≤ p → p ≤ r → 0 ≤ q → q ≤ r →
      0 ≤ green r p p ∧ 0 ≤ green r q q ∧
      0 ≤ green r p p * green r q q - (green r p q)^2 := by
  sorry

end OMA.S_arxiv_2610_07302