import Mathlib

/-!
# Restricted sums of divisors of prime powers

Source: https://arxiv.org/abs/2611.32068, Proposition 2.6, by Ahmed Gaber.

Only divisors whose positive prime exponents are at least the
threshold are counted. For every positive threshold, the resulting
sum for a prime power is strictly less than twice that prime power.
-/

namespace OMA.S_arxiv_2611_32068

noncomputable def restrictedDivisors (threshold n : ℕ) : Finset ℕ := by
  classical
  exact n.divisors.filter (fun d => ∀ p : ℕ, p.Prime →
    0 < d.factorization p → threshold ≤ d.factorization p)

noncomputable def restrictedSum (threshold n : ℕ) : ℕ :=
  ∑ d ∈ restrictedDivisors threshold n, d

theorem main : ∀ threshold p a : ℕ, 1 ≤ threshold → p.Prime →
    restrictedSum threshold (p ^ a) < 2 * p ^ a := by
  sorry

end OMA.S_arxiv_2611_32068