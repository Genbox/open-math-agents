import Mathlib

/-!
# A closed form for a two-point scalar quadratic program

Source: https://mathoverflow.net/questions/376349

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For K=2 on the real line and g₁-g₂ at least the allowed distance r≥0, the
proposed pair lies on the constraint boundary and minimizes the displayed sum
of squared errors over all feasible pairs. Other cases and larger K are not
covered.
-/
namespace OMA.S_mo_376349

theorem main (g₁ g₂ r : ℝ) (hr : 0 ≤ r) (hg : r ≤ g₁ - g₂) :
    let a := (g₁ + g₂ + r) / 2
    let b := (g₁ + g₂ - r) / 2
    (a - b)^2 ≤ r^2 ∧
      ∀ u v : ℝ, (u-v)^2 ≤ r^2 →
        (g₁-a)^2 + (g₂-b)^2 ≤ (g₁-u)^2 + (g₂-v)^2 := by
  sorry
end OMA.S_mo_376349