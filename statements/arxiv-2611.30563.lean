import Mathlib

/-!
Characterisation of proper scoring rules for an agent with entropic risk aversion
(binary state space).

Source: https://arxiv.org/abs/2611.30563, Theorem 3.1 ("Characterisation of
gamma-proper scoring rules"), Section 3.1.1 (the paper "Proper and Optimal Scoring Rules
for Risk-Averse Agents").

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Setting (Section 3). The state is `x in {0, 1}`; a belief or report is the probability
`q`, `r` in `[0, 1]` of `x = 1`. A scoring rule `s r x` is the payment when the report is
`r` and the state is `x`. An agent with entropic risk preference of coefficient `gamma > 0`
and belief `q`, reporting `r`, has certainty equivalent
`U(q, r) = -(1/gamma) * log (q * exp(-gamma * s r 1) + (1 - q) * exp(-gamma * s r 0))`.
The rule is `gamma`-proper if truthful reporting maximises it: `U(q, r) <= U(q, q)` for all
`q, r` in `[0, 1]`.

Theorem 3.1: for `gamma > 0`, `s` is `gamma`-proper iff there are a positive concave function
`G` on `[0, 1]` and supergradients `g r` of `G` at `r` (that is,
`G q <= G r + g r * (q - r)` for all `q`) with
`s r x = -(1/gamma) * log (G r + g r * (x - r))` for `r` in `[0, 1]`, `x in {0, 1}`.

Formalized in full. The paper additionally restricts to payments in a bounded interval for
its optimisation results; the characterisation itself does not use bounds, and none is
imposed here (the payments are arbitrary real numbers).
-/
namespace OMA.S_arxiv_2611_30563

open Set

/-- Certainty equivalent of an entropic-risk agent with coefficient `γ` and belief `q`
who reports `r`, under the scoring rule `s` (`s r x` is the payment for report `r`, state
`x`). -/
noncomputable def U (γ : ℝ) (s : ℝ → ℝ → ℝ) (q r : ℝ) : ℝ :=
  -(1 / γ) * Real.log (q * Real.exp (-γ * s r 1) + (1 - q) * Real.exp (-γ * s r 0))

/-- `γ`-properness: truthful reporting maximises the certainty equivalent. -/
def IsProper (γ : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ q ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, U γ s q r ≤ U γ s q q

theorem main : ∀ (γ : ℝ), 0 < γ → ∀ s : ℝ → ℝ → ℝ, IsProper γ s ↔
    ∃ G g : ℝ → ℝ, (∀ r ∈ Icc (0 : ℝ) 1, 0 < G r) ∧ ConcaveOn ℝ (Icc (0 : ℝ) 1) G ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, G q ≤ G r + g r * (q - r)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, (x = 0 ∨ x = 1) →
        s r x = -(1 / γ) * Real.log (G r + g r * (x - r))) := by
  sorry

end OMA.S_arxiv_2611_30563
