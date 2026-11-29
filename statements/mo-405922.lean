import Mathlib

/-!
# Largest digit sum of the square of an n-digit number (first four terms)

The question quotes OEIS A348300, the largest digit sum that the square of an n-digit decimal
number can have: 13, 31, 46, 63, 81, ..., and asks whether the sequence is strictly increasing.
The full question is not formalized; this file formalizes only the listed first four terms, i.e.
for n = 1, ..., 4 the maximum over n-digit numbers x (10^(n-1) <= x < 10^n) of the digit sum of
x^2 is 13, 31, 46, 63 respectively (so the first four terms are strictly increasing).

Source: https://mathoverflow.net/questions/405922
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_405922

/-- The set of digit sums of squares of n-digit decimal numbers. -/
def digitSumSquares (n : ℕ) : Set ℕ :=
  {s | ∃ x : ℕ, 10 ^ (n - 1) ≤ x ∧ x < 10 ^ n ∧ s = (Nat.digits 10 (x ^ 2)).sum}

theorem main : IsGreatest (digitSumSquares 1) 13 ∧ IsGreatest (digitSumSquares 2) 31 ∧
    IsGreatest (digitSumSquares 3) 46 ∧ IsGreatest (digitSumSquares 4) 63 := by sorry

end OMA.S_mo_405922
