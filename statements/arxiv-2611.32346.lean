import Mathlib

/-!
# Critical damping rate for a nonlinear damped transport-wave equation (pointwise Riccati reduction)

Source: https://arxiv.org/abs/2611.32346, Lemma 1 (i) and Theorem 1

The paper reduces `u_tt + c u_xt + gamma u_t = lambda u (u_t + c u_x) e^{-gamma t}` along characteristics
to the Riccati equation `dV/dtau = (lambda/2) V^2 + K`, `V(0) = A`, in the new time
`tau(t) = (1 - e^{-gamma t}) / gamma`, with `u(x, t) = V(tau(t))`.  For `K = k^2 > 0` (Lemma 1 (i))
`V(tau) = k sqrt(2/lambda) tan(k sqrt(lambda/2) tau + arctan(A sqrt(lambda/2) / k))`, which blows up at
`tau* = (pi/2 - arctan(A sqrt(lambda/2)/k)) / (k sqrt(lambda/2))`.  Theorem 1: with
`gamma_crit = 1/tau*`, for `gamma < gamma_crit` the solution blows up in finite time
`t* = -(1/gamma) ln(1 - gamma tau*)`; for `gamma = gamma_crit` it tends to infinity as `t -> infinity` with no
finite-time singularity; for `gamma > gamma_crit` it has a finite limit.

Formalization (pointwise at one fixed `x`; the PDE itself is not formalized): for `lambda, k, gamma > 0` and
every real `A`, with `u(t) = k sqrt(2/lambda) tan(theta(t))`, `theta(t) = k sqrt(lambda/2) tau(t) + arctan(...)`:
`u(0) = A`; `u` satisfies `u' = e^{-gamma t} ((lambda/2) u^2 + k^2)` for every `t >= 0` before the singularity;
and the three cases of Theorem 1 as stated above (blow-up at the stated `t*`, divergence at infinity without
finite blow-up, finite limit).  The uniqueness of the Riccati solution is not part of this statement.
-/

namespace OMA.S_arxiv_2611_32346

open Real Filter Topology

/-- `theta(t) = k sqrt(lambda/2) (1 - e^{-gamma t})/gamma + arctan (A sqrt(lambda/2)/k)`. -/
noncomputable def theta (lam k A γ t : ℝ) : ℝ :=
  k * √(lam / 2) * ((1 - exp (-γ * t)) / γ) + arctan (A * √(lam / 2) / k)

/-- `u(t) = k sqrt(2/lambda) tan (theta t)`. -/
noncomputable def uSol (lam k A γ t : ℝ) : ℝ :=
  k * √(2 / lam) * tan (theta lam k A γ t)

theorem main :
    ∀ lam k A γ : ℝ, 0 < lam → 0 < k → 0 < γ →
      let τs : ℝ := (π / 2 - arctan (A * √(lam / 2) / k)) / (k * √(lam / 2))
      uSol lam k A γ 0 = A ∧
      (∀ t : ℝ, 0 ≤ t → theta lam k A γ t < π / 2 →
        HasDerivAt (uSol lam k A γ) (exp (-γ * t) * (lam / 2 * uSol lam k A γ t ^ 2 + k ^ 2)) t) ∧
      (γ * τs < 1 →
        (∀ t : ℝ, 0 ≤ t → t < -(1 / γ) * log (1 - γ * τs) → theta lam k A γ t < π / 2) ∧
        Tendsto (uSol lam k A γ) (𝓝[<] (-(1 / γ) * log (1 - γ * τs))) atTop) ∧
      (γ * τs = 1 →
        (∀ t : ℝ, 0 ≤ t → theta lam k A γ t < π / 2) ∧
        Tendsto (uSol lam k A γ) atTop atTop) ∧
      (1 < γ * τs →
        (∀ t : ℝ, 0 ≤ t → theta lam k A γ t < π / 2) ∧
        ∃ L : ℝ, Tendsto (uSol lam k A γ) atTop (𝓝 L)) := by
  sorry

end OMA.S_arxiv_2611_32346
