import Mathlib

/-!
# A convex bound for the zero-count case

For k = 0 in the question, the requested function can be chosen as
(1/2)^x: it is convex on the real line and agrees with the probability
2⁻ⁿ at every nonnegative integer n. Thus the bound has exactly the requested
order in this case.

Source: https://mathoverflow.net/questions/272771
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_272771

theorem main : ConvexOn ℝ Set.univ (fun x : ℝ => Real.rpow (1 / 2) x) ∧
    ∀ n : ℕ, Real.rpow (1 / 2) n = 1 / (2 : ℝ) ^ n := by sorry

end OMA.S_mo_272771