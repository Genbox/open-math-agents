import Mathlib

/-!
# Farey denominators, Stern's sequence, and relatively prime multipliers

Source: https://arxiv.org/abs/2610.17267, Proposition 5.2
Author: Grace Natalie Jaffe.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For odd b > 1, 4b-2 is not representable as 2x+by with nonnegative coprime
x,y, while every larger integer is. By the paper's Theorem 2.1 this states
its proposition that g(2,b)=4b-2 without introducing the diatomic array.
-/
namespace OMA.S_arxiv_2610_17267

theorem main : ∀ b : ℕ, 1 < b → b % 2 = 1 →
    (∀ x y : ℕ, 2*x+b*y+2 = 4*b → ¬ Nat.Coprime x y) ∧
    (∀ n : ℕ, 4*b ≤ n+1 → ∃ x y : ℕ, Nat.Coprime x y ∧ n = 2*x+b*y) := by
  sorry
end OMA.S_arxiv_2610_17267