import Mathlib

/-!
# A recurrence characterization of supersingular Legendre curves: the successor 2-isogeny

Source: https://arxiv.org/abs/2611.36130, Proposition 4.3 and Lemma 4.2.
Authors: Juan Jesus Leon and Vicente Munoz.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The paper studies the recurrence `v_{n+1}^2 = (v_n^2 + 1) / (2 v_n)` and the Legendre curves
`E_v : y^2 = x (x - 1) (x - v^4)`. For one step `v -> w` of the recurrence the paper gives the explicit
map `phi_v (x, y) = ((x + v^2)^2 / (4 v^2 x), y (x^2 - v^4) / (8 v^3 x^2))` and states that it is
a 2-isogeny `E_v -> E_w` with kernel `{O, (0,0)}`, sending the two other 2-torsion points
`(1, 0)` and `(v^4, 0)` to `(w^4, 0)` (and the successor of an admissible parameter,
`v^2 != -1`, `v^4 != 1`, is again admissible).

Covered here (over any field of characteristic different from 2, for a step `v -> w`
with `2 v w^2 = v^2 + 1`, `v != 0`): the affine formulas map every affine point `(x, y)` of `E_v`
with `x != 0` to a point of `E_w`; the Legendre parameter identities
`w^4 = (v^2+1)^2 / (4 v^2)`, `w^4 - 1 = (v^2-1)^2 / (4 v^2)`; the images of the points `(1,0)`
and `(v^4,0)`; and admissibility of the successor. Not covered: the group-homomorphism /
degree-two / differential-pullback parts of the proposition (these need elliptic-curve
isogeny theory on projective curves).
-/

namespace OMA.S_arxiv_2611_36130

/-- The affine Legendre curve `y^2 = x (x - 1) (x - l)`. -/
def OnLegendre {K : Type} [Field K] (l x y : K) : Prop :=
  y ^ 2 = x * (x - 1) * (x - l)

/-- x-coordinate of the paper's map `phi_v`. -/
def phiX {K : Type} [Field K] (v x : K) : K := (x + v ^ 2) ^ 2 / (4 * v ^ 2 * x)

/-- y-coordinate of the paper's map `phi_v`. -/
def phiY {K : Type} [Field K] (v x y : K) : K := y * (x ^ 2 - v ^ 4) / (8 * v ^ 3 * x ^ 2)

theorem main : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ v w : K, v ≠ 0 → 2 * v * w ^ 2 = v ^ 2 + 1 →
    (∀ x y : K, x ≠ 0 → OnLegendre (v ^ 4) x y → OnLegendre (w ^ 4) (phiX v x) (phiY v x y)) ∧
    w ^ 4 = (v ^ 2 + 1) ^ 2 / (4 * v ^ 2) ∧
    w ^ 4 - 1 = (v ^ 2 - 1) ^ 2 / (4 * v ^ 2) ∧
    phiX v 1 = w ^ 4 ∧ phiY v 1 0 = 0 ∧ phiX v (v ^ 4) = w ^ 4 ∧ phiY v (v ^ 4) 0 = 0 ∧
    (v ^ 2 ≠ -1 → v ^ 4 ≠ 1 → w ≠ 0 ∧ w ^ 4 ≠ 1) := by
  sorry

end OMA.S_arxiv_2611_36130
