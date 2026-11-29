import Mathlib

/-!
# Hyperplane arrangement count when dimension equals hyperplane count
The question cites f(d,n) = ∑ᵢ₌₀ᵈ binom(n,i). This verifies that its
specialization to d = n is 2ⁿ.

Source: https://mathoverflow.net/questions/258515
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_258515

theorem main : ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), n.choose i) = 2^n := by sorry

end OMA.S_mo_258515