import Mathlib

/-!
# Ordinary and alternating hockey-stick identities

Source: https://arxiv.org/abs/2611.32965, Corollary 1.2, by Bernd C. Kellner.

The two orientations of the hockey-stick sum give binomial coefficients,
both with ordinary weights and with alternating signs. In the last
identity the index has been shifted by the initial lower index.
-/

namespace OMA.S_arxiv_2611_32965

def alternatingPrefix (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), ((n + 1).choose j : ℤ) * (-1) ^ (k - j)

theorem main :
    ∀ n k : ℕ, k ≤ n →
      (∑ j ∈ Finset.range (k + 1), (n - k + j).choose j) = (n + 1).choose k ∧
      (∑ j ∈ Finset.Icc k n, j.choose k) = (n + 1).choose (k + 1) ∧
      alternatingPrefix n k = (n.choose k : ℤ) ∧
      (∑ j ∈ Finset.range (n - k + 1),
        ((n + 1).choose (k + j + 1) : ℤ) * (-1) ^ j) = (n.choose k : ℤ) := by
  sorry

end OMA.S_arxiv_2611_32965