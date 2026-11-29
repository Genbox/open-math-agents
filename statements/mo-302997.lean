import Mathlib

/-!
# Second powers of a perturbed matrix

For n = 2 in the perturbation problem, the difference expands exactly as
(P+Δ)² - P² = PΔ + ΔP + Δ². This supplies an algebraic starting point
for a norm bound; it does not assume that P and Δ commute.

Source: https://mathoverflow.net/questions/302997
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_302997

theorem main : ∀ d : ℕ, ∀ P Δ : Matrix (Fin d) (Fin d) ℝ,
    (P + Δ) ^ 2 - P ^ 2 = P * Δ + Δ * P + Δ ^ 2 := by sorry

end OMA.S_mo_302997