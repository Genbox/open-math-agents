import Mathlib

/-!
# A scalar recurrence conjugate to squaring

Source: https://arxiv.org/abs/2610.24592, Proposition 5.1.
Author: Ishrak Alhajj Hassan.

For the scalar recurrence a ↦ 2a/(1+a²), the transformation z=(1-a)/(1+a)
turns each step into squaring. This gives the exact iterated formula for z.
The matrix realization and deviation estimates are omitted.
-/

namespace OMA.S_arxiv_2610_24592

noncomputable def step (a : ℝ) : ℝ := 2 * a / (1 + a ^ 2)
noncomputable def coord (a : ℝ) : ℝ := (1 - a) / (1 + a)

theorem main : ∀ a : ℝ, 0 ≤ a → a < 1 →
    ∀ t : ℕ, coord (step^[t] a) = (coord a) ^ (2 ^ t) := by
  sorry

end OMA.S_arxiv_2610_24592