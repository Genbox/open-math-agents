import Mathlib

/-!
# Ordered label intervals

Source: https://arxiv.org/abs/2611.16338, Lemma 2.1 (sufficiency).
Authors: Aleams Barra, Suhadi Wido Saputro, and Hajime Tanaka.

The numerical bounds on the sizes of three edge classes ensure that the
explicit starting labels fit within the label range and give three strictly
ordered intervals of edge weights. This formalizes the arithmetic part of
the construction; assigning the labels to graph edges is not included.
-/

namespace OMA.S_arxiv_2611_16338

theorem main : ∀ (s a b c : ℤ)
    (hs : 3 ≤ s) (ha : 0 ≤ a ∧ a ≤ s) (hb : 0 ≤ b ∧ b ≤ s)
    (hc : 0 ≤ c ∧ c ≤ s) (hab : a + b ≤ 2*s - 1)
    (hbc : b + c ≤ 2*s - 1) (habc : a + b + c ≤ 3*s - 2),
    let α := max 1 (a + 2 - s)
    let β := max 1 (α + b + 1 - s)
    1 ≤ α ∧ 1 ≤ β ∧ α + b - 1 ≤ s ∧ β + c - 1 ≤ s ∧
      a + 2 < s + 1 + α ∧ s + α + b < 2*s + β := by
  sorry

end OMA.S_arxiv_2611_16338