import Mathlib

/-!
# Counterexamples to the Strong Roberson Conjecture

Source: https://arxiv.org/abs/2610.03550, Proposition 6.
Author: Arnar Á. Kristjánsson.

If, for infinitely many positive moduli, a graph in a class has the same homomorphism counts modulo that modulus as a fixed graph H for every target, then indistinguishability by the class implies indistinguishability by H. The formulation is the more general counting-function statement, with arbitrary source and target types.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_03550

theorem main : ∀ (Source Target : Type) (count : Source → Target → ℕ)
    (F : Set Source) (H : Source) (S : Set ℕ),
    S.Infinite → (∀ m ∈ S, 0 < m) →
    (∀ m ∈ S, ∃ f ∈ F, ∀ x, count f x % m = count H x % m) →
    ∀ x y, (∀ f ∈ F, count f x = count f y) → count H x = count H y := by
  sorry

end OMA.S_arxiv_2610_03550