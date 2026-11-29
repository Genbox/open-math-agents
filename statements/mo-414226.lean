import Mathlib

/-!
# Fixed-point weight inequality for two elements

This is the n = 2 case of the question's conjectured inequality. The identity
permutation has fixed-point weight ab, the transposition has weight 1, and
there is one pair of indices on the right-hand side.

Source: https://mathoverflow.net/questions/414226
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_414226

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a*b) ≤ (1+a*b)/2 := by sorry

end OMA.S_mo_414226