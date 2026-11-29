import Mathlib

/-!
The cubic system behind the Volterra relation of the trigonal sphere coordinates.

Source: https://arxiv.org/abs/2611.28992 (Vladimir Mikhalev, "Trigonal Elliptic Coordinates on the
Sphere and Some Applications"), Section 4, equations (22)-(25).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The paper parametrizes the unit sphere by theta functions `X, Y, Z` (with `X^2+Y^2+Z^2 = 1`) and
observes that, as functions of the angular parameter `t`, they satisfy the cubic system
`X' = (α/2) X (Y^2 - Z^2)`, `Y' = (α/2) Y (Z^2 - X^2)`, `Z' = (α/2) Z (X^2 - Y^2)` (eq. (22)).
Setting `U_1 = X^2`, `U_2 = Y^2`, `U_3 = Z^2` this is the periodic three-component Volterra chain
`U_i' = α U_i (U_{i+1} - U_{i-1})`, indices mod 3 (eq. (23)), whose invariants are `∑ U_i` and
`∏ U_i` (eq. (25)).

Formalized: for ANY real `c` (playing the role of `α/2`) and any real functions `X, Y, Z`
satisfying the cubic system (22), (a) `(X^2, Y^2, Z^2)` satisfies the Volterra chain (23) with
coefficient `2c = α`, (b) `X^2 + Y^2 + Z^2` is constant, and (c) `X^2 Y^2 Z^2` is constant.
Not covered: the theta-function / Jacobi-elliptic parametrization (1)-(2) itself, the identification
of `α(q)` in (24), and the value `R(q)^(-6)` of the product in (25) (the paper itself proves the
Volterra relation only numerically; here the system (22) is the hypothesis).
-/

namespace OMA.S_arxiv_2611_28992

/-- The cubic system (22) with time-scaling constant `c` (the paper's `α/2`). -/
def CubicSystem (c : ℝ) (X Y Z : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt X (c * X t * (Y t ^ 2 - Z t ^ 2)) t ∧
    HasDerivAt Y (c * Y t * (Z t ^ 2 - X t ^ 2)) t ∧
    HasDerivAt Z (c * Z t * (X t ^ 2 - Y t ^ 2)) t

/-- The periodic three-component Volterra chain (23): `U_i' = a U_i (U_{i+1} - U_{i-1})`
with indices in `Fin 3`. -/
def VolterraChain3 (a : ℝ) (U : Fin 3 → ℝ → ℝ) : Prop :=
  ∀ (i : Fin 3) (t : ℝ), HasDerivAt (U i) (a * U i t * (U (i + 1) t - U (i - 1) t)) t

theorem main : ∀ (c : ℝ) (X Y Z : ℝ → ℝ), CubicSystem c X Y Z →
    VolterraChain3 (2 * c) ![fun t => X t ^ 2, fun t => Y t ^ 2, fun t => Z t ^ 2] ∧
    (∀ t, X t ^ 2 + Y t ^ 2 + Z t ^ 2 = X 0 ^ 2 + Y 0 ^ 2 + Z 0 ^ 2) ∧
    (∀ t, X t ^ 2 * Y t ^ 2 * Z t ^ 2 = X 0 ^ 2 * Y 0 ^ 2 * Z 0 ^ 2) := by
  sorry

end OMA.S_arxiv_2611_28992
