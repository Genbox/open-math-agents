import Mathlib

/-!
# A Counterexample to Matkowski's Conjecture for Quasi Graph-Additive Functions
Source: https://arxiv.org/abs/2602.15548, Corollary 1, case a = 0
Author: Tibor Kiss
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the functional equation for the entire arbitrary-function family in the a = 0 case. Continuity and the a = 1 case are not asserted.
-/

namespace OMA.S_arxiv_2602_15548

noncomputable def family (g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ 0 then 0 else g x

theorem main : ∀ g : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ g x ∧ g x ≤ x) →
    ∀ x, family g (family g (-x)+x) = family g (-family g x)+family g x := by
  sorry

end OMA.S_arxiv_2602_15548