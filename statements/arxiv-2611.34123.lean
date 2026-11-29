import Mathlib

/-!
# Scaled coordinate descent for convex quadratic programs: optimal two-parameter update

Source: https://arxiv.org/abs/2611.34123, Proposition 2 together with Remark 2

For `f(y) = (1/2) y^T A y - b^T y` with `A` symmetric positive definite, the paper's scaled
coordinate descent step, at a current point `x` that is already optimally scaled
(`b^T x = x^T A x`, equation (8)) and with coordinate direction `d = e_i`, minimizes
`f(alpha * x + beta * e_i)` over both `alpha, beta`.  Proposition 2 gives the closed form
`alpha = 1 + (a_i^T x)(a_i^T x - b_i) / (A_ii (x^T A x) - (a_i^T x)^2)`,
`beta = -(x^T A x)(a_i^T x - b_i) / (A_ii (x^T A x) - (a_i^T x)^2)` and the resulting value
`f(x) - (1/2) (a_i^T x - b_i)^2 / (A_ii - (a_i^T x)^2 / (x^T A x))`.  Remark 2 compares this with
ordinary coordinate descent, whose best value along `x + t e_i` is
`f(x) - (1/2) (a_i^T x - b_i)^2 / A_ii`, concluding the scaled step decreases `f` at least as much.

Formalization: `A : Matrix (Fin n) (Fin n) R` with `A.PosDef`, `x`, `b` vectors, `i` a coordinate,
`x` and `e_i = Pi.single i 1` linearly independent (the paper's hypothesis for Proposition 1/2),
`a_i^T x` is `(A *ᵥ x) i` (A is symmetric).  The conclusion has four parts: (1) the stated value
of `f` at `alpha x + beta e_i`; (2) that point is a global minimizer of `f` over the plane
`span{x, e_i}` (all `alpha', beta'`); (3) the ordinary coordinate descent optimum value is
attained and is a lower bound along the line `x + t e_i`; (4) hence the scaled value is at most the
coordinate descent value.
-/

namespace OMA.S_arxiv_2611_34123

open Matrix

/-- The quadratic objective `f(y) = (1/2) y^T A y - b^T y`. -/
noncomputable def qobj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ) : ℝ :=
  (1 / 2) * (y ⬝ᵥ (A *ᵥ y)) - b ⬝ᵥ y

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef →
    ∀ (b x : Fin n → ℝ) (i : Fin n),
      x ⬝ᵥ (A *ᵥ x) = b ⬝ᵥ x →
      LinearIndependent ℝ ![x, (Pi.single i (1 : ℝ) : Fin n → ℝ)] →
      let e : Fin n → ℝ := Pi.single i 1
      let s : ℝ := (A *ᵥ x) i
      let P : ℝ := x ⬝ᵥ (A *ᵥ x)
      let D : ℝ := A i i * P - s ^ 2
      let α : ℝ := 1 + s * (s - b i) / D
      let β : ℝ := -(P * (s - b i)) / D
      qobj A b (α • x + β • e)
          = qobj A b x - (1 / 2) * (s - b i) ^ 2 / (A i i - s ^ 2 / P) ∧
      (∀ α' β' : ℝ, qobj A b (α • x + β • e) ≤ qobj A b (α' • x + β' • e)) ∧
      ((∃ t : ℝ, qobj A b (x + t • e) = qobj A b x - (1 / 2) * (s - b i) ^ 2 / A i i) ∧
        ∀ t : ℝ, qobj A b x - (1 / 2) * (s - b i) ^ 2 / A i i ≤ qobj A b (x + t • e)) ∧
      qobj A b (α • x + β • e) ≤ qobj A b x - (1 / 2) * (s - b i) ^ 2 / A i i := by
  sorry

end OMA.S_arxiv_2611_34123
