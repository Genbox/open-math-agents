import Mathlib

/-!
# A homogeneous differential-equation substitution

Source: https://arxiv.org/abs/2611.18764, Theorem 1.2.
Authors: Joseph Kraisler, Kayla S. Miller, and Steven J. Miller.

When y satisfies y′ = g(y/x), the substitution v = y/x yields
v′ = (g(v) - v)/x at every nonzero x. This states the constructive r = 1
case; the paper's converse assertion is omitted.
-/

namespace OMA.S_arxiv_2611_18764

theorem main : ∀ (y g : ℝ → ℝ) (x : ℝ), x ≠ 0 →
    HasDerivAt y (g (y x / x)) x →
    HasDerivAt (fun t => y t / t) ((g (y x / x) - y x / x) / x) x := by
  sorry

end OMA.S_arxiv_2611_18764