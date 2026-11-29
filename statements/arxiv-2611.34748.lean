import Mathlib

/-!
The truncated Z-moment problem, order two.

Source: https://arxiv.org/abs/2611.34748 (Maria Infusino, Luca Onnis, "The truncated
Z-moment problem"), Theorem 4.2(ii) specialised to n = 2 (see also Example 5.5 and the
description of the lower facets of S_2(K_N) in Example 3.8).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

A pair `(m1, m2)` is Z-representable if it is the pair of first two moments of a
probability measure on the integers `Z`. The paper's solvability criterion for even
`n = 2` reads: `(m1, m2)` is Z-representable if and only if `L_m(p) >= 0` for every
`p` in `E_2`, where `L_m(p) = p_0 + p_1 m1 + p_2 m2` and `E_2` is the family of
polynomials `B_a(x) = (x - a)(x - a - 1)`, `a` an integer (condition (2) of the theorem
is void for `n = 2`). Since `L_m(B_a) = m2 - (2a+1) m1 + a(a+1)`, the criterion is
`m2 - (2a+1) m1 + a(a+1) >= 0` for all integers `a`.

Formalized: the order-two case, with Z-representability stated for an arbitrary measure on
`ℤ` that is a probability measure, with `x` and `x^2` integrable and the two moment
integrals equal to `m1`, `m2`. Not covered: the general order `n` criterion.
-/
namespace OMA.S_arxiv_2611_34748

open MeasureTheory

/-- `(m1, m2)` is the pair of first and second moments of a probability measure on `ℤ`. -/
def ZRepresentable (m1 m2 : ℝ) : Prop :=
  ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧
    Integrable (fun x : ℤ => (x : ℝ)) μ ∧ Integrable (fun x : ℤ => (x : ℝ) ^ 2) μ ∧
    ∫ x : ℤ, (x : ℝ) ∂μ = m1 ∧ ∫ x : ℤ, (x : ℝ) ^ 2 ∂μ = m2

theorem main : ∀ m1 m2 : ℝ, ZRepresentable m1 m2 ↔
    ∀ a : ℤ, 0 ≤ m2 - (2 * (a : ℝ) + 1) * m1 + (a : ℝ) * ((a : ℝ) + 1) := by
  sorry

end OMA.S_arxiv_2611_34748
