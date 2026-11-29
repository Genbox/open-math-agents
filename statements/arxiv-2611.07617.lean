import Mathlib

open scoped BigOperators

/-!
# The sum of prime-power complements is coprime to its argument

Source: https://arxiv.org/abs/2611.07617, Lemma 1, John M. Campbell.

For each prime dividing n, remove its entire power from n. The sum of
these prime-power complements is the function w in equation (1).
-/

namespace OMA.S_arxiv_2611_07617

def primePowerComplements (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, ordCompl[p] n

theorem main : ∀ n : ℕ, 0 < n → Nat.gcd n (primePowerComplements n) = 1 := by
  sorry

end OMA.S_arxiv_2611_07617