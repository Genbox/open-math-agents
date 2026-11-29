import Mathlib

/-!
# Multiple zeta values at non-positive integers

For a tuple `(s₁, ..., s_d)` the question defines the multiple zeta value
`ζ(s₁, ..., s_d) = ∑_{n₁ > ... > n_d > 0} n₁^{-s₁} ... n_d^{-s_d}`, and observes that this series
still converges whenever `s₁ > 1, s₁ + s₂ > 2, ..., s₁ + ... + s_d > d`. It gives two examples:
`ζ(5, -1)` converges, and `ζ(s, 0) = ζ(s - 1) - ζ(s)`.

This file formalizes both examples (depth `d = 2`, over `ℂ`, the double sum taken as the iterated sum
`∑'_{n₁ ≥ 0} ∑_{0 < n₂ < n₁}`): (1) for every natural number `s ≥ 3`,
`ζ(s, 0) = riemannZeta (s - 1) - riemannZeta s`; (2) the series defining `ζ(5, -1)` is summable
(in the `n₁` variable, with the finite inner sum over `0 < n₂ < n₁`). The restriction to integer
`s ≥ 3` in (1) (so that `s - 1 > 1`) matches the convergence condition `s₁ + s₂ > 2` for `s₂ = 0`
with `s₁ - 1 > 1`; the general theory, depth `d > 2` and the questions on number-theoretic interest
are not formalized.

Source: https://mathoverflow.net/questions/97644
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_97644

theorem main :
    (∀ s : ℕ, 3 ≤ s →
      (∑' n₁ : ℕ, ∑ n₂ ∈ Finset.Ioo 0 n₁, (1 : ℂ) / ((n₁ : ℂ) ^ s * (n₂ : ℂ) ^ (0 : ℤ))) =
        riemannZeta ((s : ℂ) - 1) - riemannZeta (s : ℂ)) ∧
    Summable (fun n₁ : ℕ => ∑ n₂ ∈ Finset.Ioo 0 n₁,
      (1 : ℂ) / ((n₁ : ℂ) ^ (5 : ℤ) * (n₂ : ℂ) ^ (-1 : ℤ))) := by
  sorry

end OMA.S_mo_97644
