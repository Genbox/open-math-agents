import Mathlib

/-!
# Conjecture 2 of the question: n = w^4 + (x^4 + y^2 + z^2)/3^4 over the naturals

The question conjectures that every natural number n can be written as
`w^4 + (x^4 + y^2 + z^2) / 3^4` with `w, x, y, z` natural numbers (OEIS A350860 holds
data for it). This file formalizes only the finite special case of Conjecture 2
for all `n` with `0 ≤ n ≤ 150`; the full conjecture and Conjecture 1 over number
fields are not claimed.

Source: https://mathoverflow.net/questions/414791

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_414791

theorem main : ∀ n : ℕ, n ≤ 150 →
    ∃ w x y z : ℕ, (w : ℚ) ^ 4 + ((x : ℚ) ^ 4 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2) / 3 ^ 4 = n := by sorry

end OMA.S_mo_414791
