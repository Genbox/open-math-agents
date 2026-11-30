import Mathlib

/-!
# A coin-representation bound with a common divisor

Source: https://arxiv.org/abs/2611.22909, Corollary 2.2.
Authors: Andrzej Grzesik, Justyna Jaworska, and Piotr Kuc.

For positive a and b, a sufficiently large multiple of gcd(a,b) is a
nonnegative integer combination of a and b. The threshold is written without
real division by multiplying through by the positive greatest common divisor.
-/

namespace OMA.S_arxiv_2611_22909

theorem main : ∀ a b n : ℕ, 0 < a → 0 < b → Nat.gcd a b ∣ n →
    (a - 1) * (b - 1) ≤ n * Nat.gcd a b →
    ∃ x y : ℕ, x * a + y * b = n := by
  sorry

end OMA.S_arxiv_2611_22909