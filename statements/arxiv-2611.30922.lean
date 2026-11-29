import Mathlib

/-!
# Telescoping of the cascading-failure recursion in a large fully connected power grid

Source: https://arxiv.org/abs/2611.30922, Lemma 1 (Closed-Form Formula for `d_critical(a_0)` in
Large Fully Connected Power Grids). The note solves the recursion of Kadloor and Santhi
(arXiv:1011.4098, Section 4) for the minimum surviving load `a_n`, the mean failed load `μ_{n-1}`,
the redistributed load `D_n` and the stagewise failure probability `p_n`.
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Setting (unit capacity, initial load `a₀ ∈ [0,1)`, exponential disturbance of mean `d_m > 0`).
Put `r(a) = exp(-(1-a)/d_m)`. The recursion is
* `p₀ = r(a₀)`, `D₁ = p₀/(1-p₀) · (1+d_m)`, `a₁ = a₀`, `p₁ = r(a₁)(e^{D₁/d_m}-1)/(1-r(a₁))`;
* for `n ≥ 2`: `a_n = a_{n-1} + D_{n-1}`, `μ_{n-1} = 1 + d_m - D_{n-1}/(e^{D_{n-1}/d_m}-1)`,
  `D_n = p_{n-1} μ_{n-1}/(1-p_{n-1})`, `p_n = r(a_n)(e^{D_n/d_m}-1)/(1-r(a_n))`;
the cascade stops (total blackout) once `a_{n-1} + D_{n-1} ≥ 1`.

In Lean, `st a₀ d_m k` is the triple `(a, D, p)` of the paper's stage `k+1` (so `st _ _ 0` is
`(a₁, D₁, p₁)`), computed by the recursion without the stopping guard; the guard is the
hypothesis `a_j < 1` below.

`main` is Lemma 1 of the paper (exact telescoping identity): as long as all minimum loads stay
below `1`, `D_n > 0`, `(a_n - a₀) + D_n = (1 + d_m + D_n) r(a_n)` (identity (6)), the recursion
reduces to the one-dimensional map `a_{n+1} = a_n + D_n = (a₀ + (1 + d_m - a_n) r(a_n))/(1 - r(a_n))`
(identity (7)), and the survival probabilities telescope, `1 - p_n = (1 - r(a_{n+1}))/(1 - r(a_n))`
(identity (8), stage form). The threshold analysis (Theorem 1) is not covered here.
-/

namespace OMA.S_arxiv_2611_30922

/-- `r(a) = exp(-(1-a)/d_m)`. -/
noncomputable def r (dm a : ℝ) : ℝ := Real.exp (-(1 - a) / dm)

/-- One step of the recursion, from the triple `(a_n, D_n, p_n)` to `(a_{n+1}, D_{n+1}, p_{n+1})`. -/
noncomputable def step (dm : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a' := s.1 + s.2.1
  let μ := 1 + dm - s.2.1 / (Real.exp (s.2.1 / dm) - 1)
  let D' := s.2.2 * μ / (1 - s.2.2)
  (a', D', r dm a' * (Real.exp (D' / dm) - 1) / (1 - r dm a'))

/-- The initial triple `(a₁, D₁, p₁)`. -/
noncomputable def init (a0 dm : ℝ) : ℝ × ℝ × ℝ :=
  let D1 := r dm a0 / (1 - r dm a0) * (1 + dm)
  (a0, D1, r dm a0 * (Real.exp (D1 / dm) - 1) / (1 - r dm a0))

/-- The triple `(a, D, p)` at stage `k + 1`, without the stopping guard. -/
noncomputable def st (a0 dm : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => init a0 dm
  | k + 1 => step dm (st a0 dm k)

theorem main : ∀ (a0 dm : ℝ), 0 ≤ a0 → a0 < 1 → 0 < dm → ∀ n : ℕ,
    (∀ k, k ≤ n + 1 → (st a0 dm k).1 < 1) →
    0 < (st a0 dm n).2.1 ∧
    ((st a0 dm n).1 - a0) + (st a0 dm n).2.1
      = (1 + dm + (st a0 dm n).2.1) * r dm (st a0 dm n).1 ∧
    (st a0 dm (n + 1)).1 = (a0 + (1 + dm - (st a0 dm n).1) * r dm (st a0 dm n).1)
      / (1 - r dm (st a0 dm n).1) ∧
    1 - (st a0 dm n).2.2 = (1 - r dm (st a0 dm (n + 1)).1) / (1 - r dm (st a0 dm n).1) := by
  sorry

end OMA.S_arxiv_2611_30922
