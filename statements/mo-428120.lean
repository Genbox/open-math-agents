import Mathlib

namespace OMA.S_mo_428120

/-- https://mathoverflow.net/questions/428120
If all three pretzel parameters are odd integers, then pq+pr+qr is 3 modulo
4 and in particular cannot equal 1. This checks the stated arithmetic
condition; it does not assert a knot-theoretic formula.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ p q r : ℤ, Odd p → Odd q → Odd r →
    (p * q + p * r + q * r) % 4 = 3 ∧ p * q + p * r + q * r ≠ 1 := by
  sorry

end OMA.S_mo_428120