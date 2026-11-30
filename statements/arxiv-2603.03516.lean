import Mathlib

/-!
# Convex and quasiconvex truncations of nonconvex functions
Source: https://arxiv.org/abs/2603.03516, Example 4.1
Author: Cornel Pintea
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

For every indicated level and positive parameter, this constructs two distinct points on the same level with the same polynomial gradient components. It does not prove injectivity on the higher overlevel set.
-/

namespace OMA.S_arxiv_2603_03516

theorem main : ∀ a c : ℝ, 0 < a → -a^4 ≤ c → c < 3*a^4 →
    ∃ x y : ℝ, 0 < x ∧
      (x^2+y^2)^2-2*a^2*(x^2-y^2)=c ∧
      ((-x)^2+y^2)^2-2*a^2*((-x)^2-y^2)=c ∧
      4*x*(x^2+y^2-a^2)=4*(-x)*((-x)^2+y^2-a^2) ∧
      4*y*(x^2+y^2+a^2)=4*y*((-x)^2+y^2+a^2) := by
  sorry

end OMA.S_arxiv_2603_03516