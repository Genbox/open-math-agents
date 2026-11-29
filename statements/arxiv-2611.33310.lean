import Mathlib

/-!
# When halving a sum agrees with summing the halves

Source: https://arxiv.org/abs/2611.33310, Lemma 2.9.
Authors: Tuan Anh Pham and Haijun Tan.

The integer part of half a finite sum of nonnegative integers equals
the sum of the integer parts precisely when at most one summand is odd.
-/

namespace OMA.S_arxiv_2611_33310

theorem main : ∀ (ι : Type) [Fintype ι] (k : ι → ℕ), by
    classical
    exact (∑ i, k i) / 2 = ∑ i, k i / 2 ↔
      (Finset.univ.filter fun i => Odd (k i)).card ≤ 1 := by
  sorry

end OMA.S_arxiv_2611_33310