import Mathlib

/-!
# On Gautschi & Stirling Identities, Asymptotics and Inequalities for the Pi (or Gamma) Function
Source: https://arxiv.org/abs/2601.21906, Proposition 19
Author: Marc Schmidlin
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

We formalize the two-sided polynomial bound of Proposition 19. The subsequent integral estimates and gamma-function bounds are not covered.
-/

namespace OMA.S_arxiv_2601_21906

theorem main : ∀ y t : ℝ, 1 ≤ y → 0 ≤ t → t ≤ 1/2 →
    (y - 1/2)*(y + 1/2) ≤ y^2-t^2 ∧
    y^2-t^2 ≤ (y + (Real.sqrt 5-2)/2-1/2)*(y + (Real.sqrt 5-2)/2+1/2) := by
  sorry

end OMA.S_arxiv_2601_21906