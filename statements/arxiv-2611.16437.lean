import Mathlib

/-!
# A Diophantine equation involving powers of 2, 3 and 7

Source: https://arxiv.org/abs/2611.16437, Lemma 6
Authors: Zafer Sıar and Refik Keskin.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

If positive exponents satisfy (2^k - 1)(3^l - 1) = 7^m - 1, both l and m
are odd. The equation is stated in the integers to preserve subtraction.
-/
namespace OMA.S_arxiv_2611_16437

theorem main : ∀ k l m : ℕ, 1 ≤ k → 1 ≤ l → 1 ≤ m →
    ((2 : ℤ)^k - 1) * ((3 : ℤ)^l - 1) = (7 : ℤ)^m - 1 →
    l % 2 = 1 ∧ m % 2 = 1 := by
  sorry
end OMA.S_arxiv_2611_16437