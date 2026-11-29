import Mathlib

/-!
# The step-size shift requirement is dimension-free

Source: https://arxiv.org/abs/2611.25463, Corollary 4.6.
Author: Alireza Moayedikia.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

For the schedule ηₜ = c/(a+t), the step ratio is bounded by (a+1)/a,
and the condition γρ < 1 is equivalent to the stated lower bound on a.
-/

namespace OMA.S_arxiv_2611_25463

theorem main : ∀ (a c γ : ℝ), 0 < a → 0 < c → 0 ≤ γ → γ < 1 →
    (∀ t : ℕ, c / (a + t) ≤ ((a + 1) / a) * (c / (a + (t+1)))) ∧
    (γ * ((a + 1) / a) < 1 ↔ γ / (1 - γ) < a) := by
  sorry

end OMA.S_arxiv_2611_25463