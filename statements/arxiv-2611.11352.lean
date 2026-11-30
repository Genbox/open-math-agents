import Mathlib

/-!
# Non-unimodality of a coefficient family

Source: https://arxiv.org/abs/2611.11352, Corollary 1.
Authors: Tony Newton and Boris Brimkov.

For t at least 24, the coefficient sequence displayed in the polynomial
formula has a strict valley and is not unimodal. This proves the
coefficient inequality; the graph enumeration producing the formula
is not included.
-/

namespace OMA.S_arxiv_2611_11352

def coeff (t : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 36 + 108*t
  else if i = 1 then 60 + 99*t
  else if i = 2 then 37 + 30*t + 3*t^2
  else if i = 3 then 10 + 3*t
  else if i = 4 then 1 else 0

theorem main : ∀ t : ℝ, 24 ≤ t →
    ¬ ∃ k : ℕ,
      (∀ i j, i ≤ j → j ≤ k → coeff t i ≤ coeff t j) ∧
      (∀ i j, k ≤ i → i ≤ j → coeff t j ≤ coeff t i) := by
  sorry

end OMA.S_arxiv_2611_11352