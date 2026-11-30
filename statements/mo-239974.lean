import Mathlib

/-!
For a squarefree cyclic quotient, the boolean interval's dual Euler sum
factors as ∏(pᵢ-1), and is positive. The following identity proves this
for any finite family of integer weights pᵢ ≥ 2; choosing distinct primes
recovers that group-complemented case of the question.

Source: https://mathoverflow.net/questions/239974
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239974

theorem main : ∀ (n : ℕ) (p : Fin n → ℤ), (∀ i, 2 ≤ p i) →
    (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ t.card * ∏ i ∈ (Finset.univ : Finset (Fin n)) \ t, p i) =
        ∏ i, (p i - 1) ∧
    0 < ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ t.card * ∏ i ∈ (Finset.univ : Finset (Fin n)) \ t, p i := by sorry

end OMA.S_mo_239974