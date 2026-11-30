import Mathlib

/-!
For S = {2}, a = 1, b = 8, c = 9 and ε = 1/2, the two inequalities in
the question differ pointwise: c > rad(c)^(3/2), while c is smaller than
rad(abc)^(3/2). The squared comparisons below are equivalent because all
quantities are positive. This does not address equivalence of the separate
finiteness assertions.

Source: https://mathoverflow.net/questions/222130
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_222130

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem main :
    1 + 8 = 9 ∧ Nat.Coprime 1 8 ∧
    (∀ p ∈ (1 : ℕ).primeFactors ∪ (8 : ℕ).primeFactors, p = 2) ∧
    rad 9 = 3 ∧ rad (1 * 8 * 9) = 6 ∧
    rad 9 ^ 3 < 9 ^ 2 ∧ 9 ^ 2 < rad (1 * 8 * 9) ^ 3 := by sorry

end OMA.S_mo_222130