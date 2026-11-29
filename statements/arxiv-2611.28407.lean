import Mathlib

/-!
# Boundary coefficients of the Genocchi triangle recurrence

Source: https://arxiv.org/abs/2611.28407, Corollary 3.3,
by Derek Hanely, Edison Muçllari, and Vasily Zadorozhnyy.

The recurrence coefficient is a rising product times a sum of
binomial coefficients and Stirling numbers of the second kind.
The identities evaluate it at the first and last permitted
boundary sizes and at parameter one.
-/

namespace OMA.S_arxiv_2611_28407

def stirlingFactor (d j : ℕ) (m : ℤ) : ℤ :=
  ∑ s ∈ Finset.range d, ((d - 1).choose s : ℤ) * (Nat.stirlingSecond s j : ℤ) *
    (m - 1) ^ (d - 1 - s)

def boundaryCoefficient (d j : ℕ) (m : ℤ) : ℤ :=
  (m + (j : ℤ) - 1) * (∏ a ∈ Finset.range (j - 1), (m + (a : ℤ)) ^ d) *
    stirlingFactor d j m

theorem main :
    ∀ d : ℕ, 3 ≤ d →
      (∀ m : ℤ, boundaryCoefficient d 1 m = m * (m ^ (d - 1) - (m - 1) ^ (d - 1))) ∧
      (∀ m : ℤ, boundaryCoefficient d (d - 1) m =
        (m + (d : ℤ) - 2) * (∏ a ∈ Finset.range (d - 2), (m + (a : ℤ)) ^ d)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ d - 1 → boundaryCoefficient d j 1 =
        (j : ℤ) * ((j - 1).factorial : ℤ) ^ d * (Nat.stirlingSecond (d - 1) j : ℤ)) := by
  sorry

end OMA.S_arxiv_2611_28407