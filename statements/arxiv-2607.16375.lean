import Mathlib

/-!
# Directed Extended Zero Divisor Graphs Of Non-Commutative Semigroups

Source: https://arxiv.org/abs/2607.16375, Lemma 3.3
Authors: Defne Somer, Didem Yesil, Ismail Naci Cangul.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The left and right annihilators of the square equal those of x exactly
when all positive powers have the same respective annihilators. This is
stated for monoids with zero, without the paper's non-nilpotence hypothesis.
-/
namespace OMA.S_arxiv_2607_16375

theorem main : ∀ (S : Type) [MonoidWithZero S] (x : S),
    ((∀ a, a*x^2 = 0 ↔ a*x = 0) ↔
      (∀ n : ℕ, 1 ≤ n → ∀ a, a*x^n = 0 ↔ a*x = 0)) ∧
    ((∀ a, x^2*a = 0 ↔ x*a = 0) ↔
      (∀ n : ℕ, 1 ≤ n → ∀ a, x^n*a = 0 ↔ x*a = 0)) := by
  sorry
end OMA.S_arxiv_2607_16375