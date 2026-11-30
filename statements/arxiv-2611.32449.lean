import Mathlib

/-!
# Differential-inequality core of the shock-formation criterion for the Arrhenius look-ahead traffic model

Source: https://arxiv.org/abs/2611.32449 (Jian Chen, Zhaonan Luo, Zhaoyang Yin, "Shock formation in
traffic flow models with Arrhenius look-ahead interactions", 2026), proof of Theorem 1.2.

Theorem 1.2 treats `u_t + (u (1 - u) e^{-ubar})_x = 0` with the linear interaction potential of
look-ahead distance `γ > 0`. If `u₀'(x₀) > 1/γ` at one point, the slope `g(t) = u_x(t, q(t, x₀))`
along the characteristic through `x₀` satisfies, for `g(t) ≥ 1/γ`, the Riccati-type inequality
`g'(t) ≥ (2/e) g(t) (g(t) - 1/γ)` (inequality (3.1) of the proof, with `e = exp 1`), and integrating it gives
the lifespan bound `T ≤ (e γ / 2) log (γ u₀'(x₀) / (γ u₀'(x₀) - 1))`.

Formalization: this file formalizes exactly that last step, the ODE comparison lemma of the proof,
and not the PDE (existence, a priori bounds on `u`, derivation of the inequality for `g`). Given
`γ > 0`, `T > 0`, a function `g` continuous on `[0, T)` and differentiable on `(0, T)` with
derivative `g'`, with `g 0 > 1/γ` and `g' t ≥ (2/e) g t (g t - 1/γ)` whenever `g t ≥ 1/γ`, the
horizon obeys `T ≤ (e γ / 2) log (γ g 0 / (γ g 0 - 1))`; in particular `g` cannot stay finite
beyond that time.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_32449

/-- The Riccati comparison step in the proof of Theorem 1.2 of arXiv:2611.32449: a function with
`g' ≥ (2/e) g (g - 1/γ)` wherever `g ≥ 1/γ`, starting above `1/γ`, cannot exist on `[0, T)`
beyond the time `(e γ / 2) log (γ g(0) / (γ g(0) - 1))`. -/
theorem main : ∀ (γ T : ℝ) (g g' : ℝ → ℝ), 0 < γ → 0 < T →
    ContinuousOn g (Set.Ico 0 T) → (∀ t ∈ Set.Ioo 0 T, HasDerivAt g (g' t) t) →
    1 / γ < g 0 →
    (∀ t ∈ Set.Ioo 0 T, 1 / γ ≤ g t → 2 / Real.exp 1 * g t * (g t - 1 / γ) ≤ g' t) →
    T ≤ Real.exp 1 * γ / 2 * Real.log (γ * g 0 / (γ * g 0 - 1)) := by
  sorry

end OMA.S_arxiv_2611_32449
