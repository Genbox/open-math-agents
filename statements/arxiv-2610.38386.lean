import Mathlib

/-!
# Moments of a zero-line-sum array

Source: https://arxiv.org/abs/2610.38386, Proposition 3.3(a).
Author: Kyle Elliott Mathewson.

If every row and column of an array sums to zero, its inner product with
any sum of a row-dependent and a column-dependent weight vanishes. The
additional assertion about diagonal weights is omitted.
-/

namespace OMA.S_arxiv_2610_38386

theorem main : ∀ (n : ℕ) (f : Fin n → Fin n → ℝ) (a b : Fin n → ℝ),
    (∀ i, ∑ j, f i j = 0) → (∀ j, ∑ i, f i j = 0) →
    (∑ i, ∑ j, (a i + b j) * f i j) = 0 := by
  sorry

end OMA.S_arxiv_2610_38386