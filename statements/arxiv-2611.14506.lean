import Mathlib

/-!
# Non-unimodality with separated terms

Source: https://arxiv.org/abs/2611.14506, Theorem 3.2.
Author: Adam Tilèpe.

For every r ≥ 2, the coefficient sequence of 1 + q^r is not unimodal.
The statement treats the coefficient sequence directly; the exchange
mutation and its geometric interpretation are not included.
-/

namespace OMA.S_arxiv_2611_14506

theorem main : ∀ (r : ℕ) (hr : 2 ≤ r),
    let a : ℕ → ℕ := fun i => if i = 0 ∨ i = r then 1 else 0
    ¬ ∃ k : ℕ,
      (∀ i j, i ≤ j → j ≤ k → a i ≤ a j) ∧
      (∀ i j, k ≤ i → i ≤ j → a j ≤ a i) := by
  sorry

end OMA.S_arxiv_2611_14506