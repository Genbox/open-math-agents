import Mathlib

/-!
# Enumerating integral points on triangles in R³

Source: https://arxiv.org/abs/2610.20899, Lemma 2.8, second assertion
Authors: Max Aldrich, Daniel Gulbrandsen, Clara Keddy.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For positive integers a,b,i,j, congruence of i and j modulo b/gcd(a,b)
implies equality of the fractional parts of ia/b and ja/b. Since the common
denominator is positive, the latter is equivalently equality of remainders.
The first assertion of Lemma 2.8 is not included.
-/
namespace OMA.S_arxiv_2610_20899

theorem main : ∀ a b i j : ℕ, 0 < a → 0 < b → 0 < i → 0 < j →
    i % (b / Nat.gcd a b) = j % (b / Nat.gcd a b) →
    (i*a) % b = (j*a) % b := by
  sorry
end OMA.S_arxiv_2610_20899