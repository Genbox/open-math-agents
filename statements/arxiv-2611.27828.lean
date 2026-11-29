import Mathlib

/-!
# Weighted composition recurrence for q-binary trials

Source: https://arxiv.org/abs/2611.27828v2, Lemma 3.2.
Authors: Jungtaek Oh and Nurzhan Sapargali.

The weight of a composition with r parts in `{0, …, k}` is q raised
to the sum of its parts weighted by their zero-based positions.
Separating the last part gives the recurrence for the weights at a
fixed total, with the one-part base case and the zero values outside
the possible range. The total is an integer to accommodate subtraction
of the last part.
-/

namespace OMA.S_arxiv_2611_27828

open scoped BigOperators

noncomputable def weightedCount (q : ℝ) (r : ℕ) (s : ℤ) (k : ℕ) : ℝ :=
  if r = 0 then 0 else
    ∑ x : Fin r → Fin (k + 1),
      if (∑ i : Fin r, ((x i).val : ℤ)) = s then
        q ^ (∑ i : Fin r, i.val * (x i).val)
      else 0

theorem main :
    ∀ (q : ℝ) (k : ℕ), 0 < q → q ≤ 1 →
      (∀ (r : ℕ) (s : ℤ), weightedCount q (r + 2) s k =
        ∑ a : Fin (k + 1), q ^ (a.val * (r + 1)) *
          weightedCount q (r + 1) (s - (a.val : ℤ)) k) ∧
      (∀ (s : ℤ), 0 ≤ s → s ≤ (k : ℤ) → weightedCount q 1 s k = 1) ∧
      (∀ (r : ℕ) (s : ℤ), r = 0 ∨ s < 0 ∨ (k : ℤ) * r < s →
        weightedCount q r s k = 0) := by
  sorry

end OMA.S_arxiv_2611_27828