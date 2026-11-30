import Mathlib

/-!
# Explicit traveling waves of a bistable lattice equation with logistic profile

Source: https://arxiv.org/abs/2611.37696, Corollary 3 (logistic profile).
Title: Collapse of propagation failure and explicit traveling waves for bistable lattice equations.

The lattice differential equation (LDE) is
`u_n' = u_{n-1} - 2 u_n + u_{n+1} + g(u_n, a)` (diffusion `d = 1`). For the logistic profile
`Φ(ξ) = 1 / (1 + e^{-ξ})` the paper gives the nonlinearity `g_log(u, a)` of its display (19)
and the wave speed `c_log(a)` of its display (20), and claims that `u_n(t) = Φ(n - c_log(a) t)`
is a traveling wave solution for every `a ∈ (0, 1)`, and that for `a = 1/2` (where the speed
vanishes) the sequence `u_n = Φ(ξ0 + n)` is a stationary (pinned) solution for every `ξ0`.

Formalization notes: `main` states exactly these two claims: for every `a ∈ (0, 1)`, integer `n`
and time `t`, the function `t ↦ Φ(n - c_log(a) t)` has derivative equal to the right-hand side of
the LDE at `(n, t)`; and for `a = 1/2` the stationary equation holds for all `ξ0` and `n`. The
bistability of `g_log(·, a)` (which the paper derives from its Theorem 2) is not part of this
statement.
-/

namespace OMA.S_arxiv_2611_37696

/-- The logistic profile `Φ(ξ) = 1 / (1 + e^{-ξ})`. -/
noncomputable def Phi (ξ : ℝ) : ℝ := 1 / (1 + Real.exp (-ξ))

/-- The bistable nonlinearity `g_log(u, a)` of display (19) of the paper, `e = exp 1`. -/
noncomputable def gLog (u a : ℝ) : ℝ :=
  u * (1 - u) * (u - a) * (Real.exp 1 - 1) ^ 2 *
      ((Real.exp 1 - 1) ^ 2 * (a * (2 * u - 1) + 1 - u) + 2 * Real.exp 1) /
    ((Real.exp 1 * a - a + 1) * (Real.exp 1 + a - Real.exp 1 * a) *
      (Real.exp 1 * u - u + 1) * (Real.exp 1 + u - Real.exp 1 * u))

/-- The wave speed `c_log(a)` of display (20) of the paper. -/
noncomputable def cLog (a : ℝ) : ℝ :=
  (2 * a - 1) * (Real.exp 1 - 1) ^ 2 /
    ((Real.exp 1 * a - a + 1) * (Real.exp 1 + a - Real.exp 1 * a))

theorem main : (∀ a : ℝ, 0 < a → a < 1 → ∀ (n : ℤ) (t : ℝ),
      HasDerivAt (fun s : ℝ => Phi ((n : ℝ) - cLog a * s))
        (Phi ((n : ℝ) - 1 - cLog a * t) - 2 * Phi ((n : ℝ) - cLog a * t) +
          Phi ((n : ℝ) + 1 - cLog a * t) + gLog (Phi ((n : ℝ) - cLog a * t)) a) t) ∧
    (∀ (ξ0 : ℝ) (n : ℤ),
      Phi (ξ0 + ((n : ℝ) - 1)) - 2 * Phi (ξ0 + n) + Phi (ξ0 + ((n : ℝ) + 1)) +
        gLog (Phi (ξ0 + n)) (1 / 2) = 0) := by
  sorry

end OMA.S_arxiv_2611_37696
