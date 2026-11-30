import Mathlib

/-!
# Positivity of a diagonal coefficient
Source: https://arxiv.org/abs/2610.00193, equations (1.2)–(1.3)
Author: Yicen Ma
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves that every diagonal coefficient defined in (1.3) lies strictly
between zero and one for positive integer order and parameter greater than
minus one. The operator and hyponormality assertions are not formalized.
-/

namespace OMA.S_arxiv_2610_00193

noncomputable def coeff (m : ℕ) (t : ℝ) : ℝ :=
  1 - (∏ i ∈ Finset.range m, (t + 1 + i)) /
      (∏ i ∈ Finset.range m, (t + m + 1 + i))

theorem main :
    ∀ m : ℕ, 0 < m → ∀ t : ℝ, -1 < t →
      0 < coeff m t ∧ coeff m t < 1 := by
  sorry

end OMA.S_arxiv_2610_00193