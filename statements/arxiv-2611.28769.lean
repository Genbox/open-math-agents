import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius

/-!
# Taylor expansion of the Jordan factor at the critical point

Source: https://arxiv.org/abs/2611.28769, Theorem 2.1, equation (2.4),
Dongkyu Lim and Abdelmejid Bayad.

This is the Taylor expansion of the complex-exponent Jordan factor in
Theorem 2.1, with the exponent simplified to minus twice the offset
from the critical point. The coefficients are the generalized von
Mangoldt sums over divisors.
-/

namespace OMA.S_arxiv_2611_28769

noncomputable def jordanFactor (N : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (d : ℂ) ^ z

noncomputable def logMoment (N k : ℕ) : ℂ :=
  ∑ d ∈ N.divisors, (μ (N / d) : ℂ) * (Real.log (d : ℝ) : ℂ) ^ k

theorem main : ∀ (N : ℕ) (u : ℂ), 1 ≤ N →
    HasSum (fun k : ℕ => (-2 : ℂ) ^ k / (k.factorial : ℂ) * logMoment N k * u ^ k)
      (jordanFactor N (-2 * u)) := by
  sorry

end OMA.S_arxiv_2611_28769