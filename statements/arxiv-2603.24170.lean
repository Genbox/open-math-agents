import Mathlib

/-!
# Counting lottery tickets by their number of matches

Source: https://arxiv.org/abs/2603.24170, equations (1) and (2).
Author: Ralph Stömmer.

The sum of the numbers of tickets with exactly t matches equals the total
number of tickets, for any drawing size at most the size of the pool.
-/

namespace OMA.S_arxiv_2603_24170

theorem main : ∀ n p : ℕ, p ≤ n →
    (∑ t ∈ Finset.range (p + 1), p.choose t * (n - p).choose (p - t)) =
      n.choose p := by
  sorry

end OMA.S_arxiv_2603_24170