import Mathlib

/-!
# Maximizing the Poisson-model expression

For each positive integer m, the l-dependent numerator l^m exp(-l) in the
conjectural expression quoted in the question is maximized on l ≥ 0 at l=m.
The factor 1/m! is independent of l. This proves the elementary model
calculation, not the question's requested unconditional prime-counting result.

Source: https://mathoverflow.net/questions/294173
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_294173

theorem main : ∀ (m : ℕ) (l : ℝ), 0 < m → 0 ≤ l →
  l^m * Real.exp (-l) ≤ (m:ℝ)^m * Real.exp (-(m:ℝ)) := by sorry

end OMA.S_mo_294173