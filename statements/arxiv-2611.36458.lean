import Mathlib

/-!
# Certified benefit intervals for network changes under user equilibrium

Source: https://arxiv.org/abs/2611.36458, proof of Theorem 1 and Section 4.3 (BPR identity).

Two deterministic ingredients of the paper are formalized.
(1) In the proof of Theorem 1 the lower bound uses `p(γ, G)`, "the maximum of
`γ √e - e` over `0 ≤ e ≤ G`", with `p(γ, G) = γ √G - G` if `γ ≥ 2 √G` and `γ² / 4` otherwise.
We state that this value is the greatest element of that set (for `γ, G > 0`).
(2) For a BPR link cost `t(x) = t0 (1 + α (x / c)^β)` the marginal congestion externality
satisfies `t'(x) x = β (t(x) - t0)`, i.e. `β` times the delay of the link (identity used
in Proposition 3), for flows `x > 0`.

NOT covered: the equilibrium and convergence-gap framework (Theorem 1 itself, Theorem 2,
Proposition 3's bound on the externality weight).
-/

namespace OMA.S_arxiv_2611_36458

/-- BPR link cost function `t0 (1 + α (x / c)^β)`. -/
noncomputable def bpr (t0 α c β : ℝ) (x : ℝ) : ℝ := t0 * (1 + α * (x / c) ^ β)

/-- The value `p(γ, G)` of the paper. -/
noncomputable def pVal (γ G : ℝ) : ℝ :=
  if 2 * Real.sqrt G ≤ γ then γ * Real.sqrt G - G else γ ^ 2 / 4

theorem main :
    (∀ γ G : ℝ, 0 < γ → 0 < G →
      IsGreatest {v : ℝ | ∃ e ∈ Set.Icc (0 : ℝ) G, v = γ * Real.sqrt e - e} (pVal γ G)) ∧
    (∀ t0 α c β x : ℝ, 0 < t0 → 0 ≤ α → 0 < c → 1 ≤ β → 0 < x →
      x * deriv (bpr t0 α c β) x = β * (bpr t0 α c β x - t0)) := by
  sorry

end OMA.S_arxiv_2611_36458
