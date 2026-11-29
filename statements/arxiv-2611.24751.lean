import Mathlib

open scoped BigOperators

/-!
# Strict unimodality of products with a q-integer

Source: https://arxiv.org/abs/2611.24751, Lemma 2.9, by Gaston Burrull,
Zhitong Alex Li, Shixuan Zeng and Xinyuan Zhang.

Coefficients are indexed by integers and extended by zero off the
degree interval. Multiplying by a q-integer sums a window of coefficients.
-/

namespace OMA.S_arxiv_2611_24751

structure Unimodal (d : ℤ) (b : ℤ → ℤ) : Prop where
  outside : ∀ i, i < 0 ∨ d < i → b i = 0
  symmetric : ∀ i, b (d - i) = b i
  positive : 0 < b 0
  increases : ∀ i, 0 < i → 2 * i ≤ d → b (i - 1) < b i

def qProduct (m : ℕ) (b : ℤ → ℤ) (i : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (m + 1), b (i - j)

theorem main : ∀ (d : ℕ) (b : ℤ → ℤ), Unimodal d b →
    (∀ m : ℕ, 1 ≤ m → m < d → Unimodal ((d : ℤ) + m) (qProduct m b)) ∧
    (∀ t j : ℤ, 1 ≤ t → t ≤ d → 0 ≤ j → 2 * j < d + t →
      0 < b j - b (j - t)) := by
  sorry

end OMA.S_arxiv_2611_24751