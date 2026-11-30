import Mathlib

/-!
The test-function computation for the Rellich-type inequality on the unit ball.

Source: https://arxiv.org/abs/2611.34822 (Ali Barki, Shubham Gupta, Yaozhong Qiu, "A Rellich-type
inequality for the sphere"), proof of the asymptotic optimality in Theorem 1.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Theorem 1 of the paper: for `u` smooth with compact support in the unit ball `B` of `R^d`,
`∫_B |(Δ+1)u|^2 ≥ C_d ∫_B |u|^2/(1-|x|^2)^2` with `C_d = 8d^2+16d-32` (`d ≥ 2`), and `C_d` is
asymptotically sharp: the optimal constant is `C_d + O(1/d)`. The upper half of the sharpness is
proved by testing with the radial function `u(r) = (1-r^2)^2` (not compactly supported, but in
`H^2_0`), for which the paper states that the Rayleigh quotient equals
`8(d^4+16d^3+72d^2+64d+6)/((d+6)(d+8))`, which is `C_d + O(1/d)`.

Formalized, for every dimension `d ≥ 1`, with `Δu = u'' + (d-1)/r u'` the radial Laplacian
(`radialLap`) and `testFn r = (1-r^2)^2`:
(a) `(Δ+1) testFn (r) = (1-4d) + (4d+6) r^2 + r^4` for `r > 0`;
(b) the radial Rayleigh quotient (the surface measure of the sphere cancels)
`∫_0^1 r^(d-1) ((Δ+1)u)^2 dr / ∫_0^1 r^(d-1) u^2/(1-r^2)^2 dr` equals the paper's rational function;
(c) it differs from `8d^2+16d-32` by at most `1776/d`.
Not covered: the inequality of Theorem 1 itself for all `u`, the lower bound on the optimal constant,
Theorem 2 and Proposition 3.
-/

namespace OMA.S_arxiv_2611_34822

/-- Radial Laplacian in dimension `d`: `u'' + (d-1)/r · u'`. -/
noncomputable def radialLap (d : ℕ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + ((d : ℝ) - 1) / r * deriv u r

/-- The test function `(1 - r^2)^2`. -/
noncomputable def testFn (r : ℝ) : ℝ := (1 - r ^ 2) ^ 2

/-- Radial Rayleigh quotient `∫ |(Δ+1)u|^2 / ∫ |u|^2/(1-r^2)^2` of the test function. -/
noncomputable def rayleigh (d : ℕ) : ℝ :=
  (∫ r in (0 : ℝ)..1, r ^ (d - 1) * (radialLap d testFn r + testFn r) ^ 2) /
    ∫ r in (0 : ℝ)..1, r ^ (d - 1) * (testFn r ^ 2 / (1 - r ^ 2) ^ 2)

theorem main : ∀ d : ℕ, 1 ≤ d →
    (∀ r : ℝ, 0 < r → radialLap d testFn r + testFn r =
      (1 - 4 * (d : ℝ)) + (4 * d + 6) * r ^ 2 + r ^ 4) ∧
    rayleigh d = 8 * ((d : ℝ) ^ 4 + 16 * d ^ 3 + 72 * d ^ 2 + 64 * d + 6) / ((d + 6) * (d + 8)) ∧
    abs (rayleigh d - (8 * (d : ℝ) ^ 2 + 16 * d - 32)) ≤ 1776 / (d : ℝ) := by
  sorry

end OMA.S_arxiv_2611_34822
