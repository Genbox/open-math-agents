import Mathlib

/-!
# KdV soliton profile: the normalized dual chain identities

Source: https://arxiv.org/abs/2611.37818, Lemma 3.1 and equations (1.2), (3.2), (3.4)
(paper on a closed speed-position SDE for KdV solitons under multiplicative noise).
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The soliton of KdV in the paper's normalization is `Q_c(y) = 3 c sech^2 (sqrt c y / 2)` for
`c > 0`, solving `Q'' - c Q + Q^2 / 2 = 0` (eq. (1.2)). With `L_c = -d^2/dy^2 + c - Q_c`,
`Qdot_c = d Q_c / d c` and the nondecaying primitive `Z_c` of `Qdot_c` (eq. (3.2)), Lemma 3.1 records
`L_c Q_c' = 0`, `L_c Qdot_c = -Q_c`, and the normalizing integrals behind `D_c`.

`main` formalizes, for every `c > 0`: the profile equation; `L_c Q_c' = 0`; `L_c Qdot_c = -Q_c`
(with `Qdot_c` the genuine derivative in `c`, `L_c` the genuine second-order operator, via `deriv`);
that `Z_c(y) = 3 c^(-1/2) (1 + tanh(sqrt c y / 2)) + y Q_c(y) / (2 c)` is a primitive of `Qdot_c`
with `Z_c(-infinity) = 0` and `Z_c(+infinity) = 6 / sqrt c`; and the integrals
`int Q_c = 12 sqrt c`, `int Q_c^2 = 24 c^(3/2)`.
Not covered: the adjoint identities for `A_c = d/dy L_c` in weighted pairings, the values
`<Q_c', P_c> = -D_c`, `<Qdot_c, P_c> = 0`.
-/

namespace OMA.S_arxiv_2611_37818

open MeasureTheory Filter Topology

/-- The soliton profile `Q_c(y) = 3 c sech^2 (sqrt c y / 2)`. -/
noncomputable def Q (c y : ℝ) : ℝ := 3 * c * ((Real.cosh (Real.sqrt c * y / 2))⁻¹) ^ 2

/-- Derivative of the profile in the speed parameter, `Qdot_c(y) = (d/dc) Q_c(y)`. -/
noncomputable def Qdot (c y : ℝ) : ℝ := deriv (fun c' => Q c' y) c

/-- The linearized operator `L_c f = -f'' + c f - Q_c f`. -/
noncomputable def L (c : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := -deriv (deriv f) y + c * f y - Q c y * f y

/-- The nondecaying primitive of `Qdot_c`, equation (3.2) of the paper. -/
noncomputable def Z (c y : ℝ) : ℝ :=
  3 / Real.sqrt c * (1 + Real.tanh (Real.sqrt c * y / 2)) + y / (2 * c) * Q c y

theorem main : ∀ c : ℝ, 0 < c →
    (∀ y, deriv (deriv (Q c)) y - c * Q c y + Q c y ^ 2 / 2 = 0) ∧
    (∀ y, L c (deriv (Q c)) y = 0) ∧
    (∀ y, L c (fun y => Qdot c y) y = - Q c y) ∧
    (∀ y, HasDerivAt (Z c) (Qdot c y) y) ∧
    Tendsto (Z c) atBot (𝓝 0) ∧ Tendsto (Z c) atTop (𝓝 (6 / Real.sqrt c)) ∧
    ∫ y, Q c y = 12 * Real.sqrt c ∧ ∫ y, Q c y ^ 2 = 24 * Real.sqrt c ^ 3 := by
  sorry

end OMA.S_arxiv_2611_37818
