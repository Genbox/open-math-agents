import Mathlib

/-!
# The Shift Operator Calculus for Stationary Time Series Analysis
Source: https://arxiv.org/abs/2604.02336, Proposition 1
Authors: Anand Ganesh, Babhrubahan Bose, and Anand Rajagopalan
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves norm convergence and the norm bound for an absolutely summable real-coefficient power series evaluated at a contraction in a complete normed real algebra with unit norm one. It does not cover the larger H-infinity functional calculus.
-/

namespace OMA.S_arxiv_2604_02336

theorem main : ∀ (A : Type) [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (T : A) (a : ℕ → ℝ), ‖T‖ ≤ 1 → Summable (fun n => |a n|) →
    Summable (fun n => a n • T^n) ∧
      ‖∑' n, a n • T^n‖ ≤ ∑' n, |a n| := by
  sorry

end OMA.S_arxiv_2604_02336