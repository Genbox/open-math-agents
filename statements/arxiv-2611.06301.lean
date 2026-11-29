import Mathlib

open PowerSeries

/-!
# The binomial expansion of a Bradley–Zhao factor

Source: https://arxiv.org/abs/2611.06301, equation (2.5),
Jan-Willem M. van Ittersum.

The coefficient of degree m times n in the expansion of the
Bradley–Zhao factor is the binomial coefficient choosing k minus one
from m. The other coefficients vanish. The identity is written after
multiplication by the denominator, whose constant coefficient is one.
-/

namespace OMA.S_arxiv_2611_06301

noncomputable def binomialExpansion (n k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if n ∣ j then (Nat.choose (j/n) (k-1) : ℚ) else 0

theorem main : ∀ n k : ℕ, 0 < n → 0 < k →
    binomialExpansion n k * (1 - X^n)^k = X^(n*(k-1)) := by
  sorry

end OMA.S_arxiv_2611_06301