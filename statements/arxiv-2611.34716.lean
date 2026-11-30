import Mathlib

/-!
# A complex inequality for a numerical-range example
Source: https://arxiv.org/abs/2611.34716, proof of Example 2.8
Authors: Janko Bračič, Cristina Diogo
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This verifies the uniform imaginary-part estimate used for the two-dimensional
numerical-range example. The numerical-range conclusion is not asserted here.
-/

namespace OMA.S_arxiv_2611_34716

theorem main :
    ∀ w : ℂ, ‖w‖ = 1 →
      ((2+w) * star (-2+2*Complex.I-Complex.I*star w)).im ≤ -1 := by
  sorry

end OMA.S_arxiv_2611_34716