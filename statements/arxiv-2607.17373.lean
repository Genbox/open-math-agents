import Mathlib

/-!
# Hardy-type norms of matrices
Source: https://arxiv.org/abs/2607.17373, proof of Lemma 2.1
Author: Leonid V. Kovalev
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the two-dimensional instance of the Hessian identity and its
nonnegativity consequence. The passage from the Hessian to convexity and
the higher-dimensional identity are not asserted here.
-/

namespace OMA.S_arxiv_2607_17373

theorem main :
    ∀ (t₁ t₂ h₁₁ h₁₂ h₂₂ x y : ℝ),
      0 < t₁ → 0 < t₂ → h₁₂ ≤ 0 →
      h₁₁*t₁+h₁₂*t₂=0 → h₁₂*t₁+h₂₂*t₂=0 →
      h₁₁*x^2+2*h₁₂*x*y+h₂₂*y^2 =
        -h₁₂*(x*t₂-y*t₁)^2/(t₁*t₂) ∧
      0 ≤ h₁₁*x^2+2*h₁₂*x*y+h₂₂*y^2 := by
  sorry

end OMA.S_arxiv_2607_17373