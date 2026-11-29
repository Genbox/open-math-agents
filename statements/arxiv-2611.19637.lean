import Mathlib

/-!
# Laguerre inequality for real-rooted polynomials (Turan-type inequalities)

Source: https://arxiv.org/abs/2611.19637, Theorems 3 and 4

For a real polynomial `p` the paper studies the expression
`v(p)(x) = p'(x)^2 - p(x) * p''(x)` (the case `g = 1` of `v_g`).
Theorem 3 (Laguerre): if `p` has only real zeros then `v(p)(x) >= 0` for all real `x`.
Theorem 4: if `p` has degree at least 1 and only real and distinct zeros then
`v(p)(x) > 0` for all real `x`.

Formalization: "only real zeros" is `p.roots.card = p.natDegree` (all complex roots,
counted with multiplicity, are real); "distinct" is `p.roots.Nodup`. The statement
below is the conjunction of Theorem 3 and Theorem 4, with no restriction on `p`
other than the stated hypotheses.
-/

namespace OMA.S_arxiv_2611_19637

open Polynomial

/-- `v(p)(x) = p'(x)^2 - p(x) p''(x)`. -/
noncomputable def laguerreV (p : ℝ[X]) (x : ℝ) : ℝ :=
  (derivative p).eval x ^ 2 - p.eval x * (derivative (derivative p)).eval x

theorem main :
    (∀ p : ℝ[X], p.roots.card = p.natDegree → ∀ x : ℝ, 0 ≤ laguerreV p x) ∧
    (∀ p : ℝ[X], 1 ≤ p.natDegree → p.roots.card = p.natDegree → p.roots.Nodup →
      ∀ x : ℝ, 0 < laguerreV p x) := by
  sorry

end OMA.S_arxiv_2611_19637
