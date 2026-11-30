import Mathlib

/-!
# Negative indices in a polynomial recurrence

Source: https://arxiv.org/abs/2611.27575, Lemma 2.2, equation (2.2).
Author: Tianxing Yu.

For the two-sided polynomial recurrence U₋₁ = 0, U₀ = 1 and
Uₘ₊₁ = X Uₘ - Uₘ₋₁, negative indices satisfy U₋ₘ₋₂ = -Uₘ.
The separate Laurent-polynomial identity is omitted.
-/

namespace OMA.S_arxiv_2611_27575

theorem main : ∀ m : ℤ,
    Polynomial.Chebyshev.S ℤ (-m - 2) = -Polynomial.Chebyshev.S ℤ m := by
  sorry

end OMA.S_arxiv_2611_27575