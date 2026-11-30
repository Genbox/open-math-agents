import Mathlib

/-!
# A power-sum identity

Source: https://arxiv.org/abs/2601.19465, Lemma 2.1.

A sum of consecutive powers of degree p + 1 equals the triangular array
of degree-p powers obtained by summing the tails from 1 through n.
-/

namespace OMA.S_arxiv_2601_19465

theorem main : ∀ n p : ℕ,
    (∑ j ∈ Finset.Icc 1 n, j ^ (p + 1)) =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc i n, j ^ p := by
  sorry

end OMA.S_arxiv_2601_19465