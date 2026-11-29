import Mathlib

/-!
# Tilted binomial moments

Source: https://arxiv.org/abs/2611.33540, Lemma 4.2.
Authors: Constanza Gacitúa Fuentes, Marcos Kiwi, and Matías Pavez-Signé.

For a binomial random variable with parameters `N` and `q`, the expectation
of `(Z.choose r) * z ^ (Z - r)` is
`(N.choose r) * q ^ r * (1 - q + q * z) ^ (N - r)`.
The expectation is represented by the integral against Mathlib's binomial law.
-/

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace OMA.S_arxiv_2611_33540

theorem main :
    ∀ (N r : ℕ) (q : I) (z : ℝ), r ≤ N → 0 < z → z ≤ 1 →
    (∫ k : ℕ, (k.choose r : ℝ) * z ^ (k - r) ∂binomial N q) =
      (N.choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ) + (q : ℝ) * z) ^ (N - r) := by
  sorry

end OMA.S_arxiv_2611_33540