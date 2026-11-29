import Mathlib

/-!
# Mutation of normalized coefficient ratios

Source: https://arxiv.org/abs/2611.34294, Proposition 2.7(1).
Author: Koji Amagai.

Only the coefficient data of adjacent seeds enter this formula.
The auxiliary addition on the multiplicative coefficient group is
written as op, with its left distributivity stated explicitly.
-/

namespace OMA.S_arxiv_2611_34294

theorem main : ∀ (ι P : Type) [DecidableEq ι] [CommGroup P]
    (op : P → P → P) (k : ι) (b : ι → ι → ℤ)
    (pPlus pMinus pPlus' pMinus' p : ι → P),
    (∀ a x y, op (a * x) (a * y) = a * op x y) →
    (∀ i, op (pPlus i) (pMinus i) = p i) →
    (∀ x y, op x y = op y x) →
    pPlus' k = pMinus k → pMinus' k = pPlus k →
    (∀ i, i ≠ k → pPlus' i / pMinus' i =
      (pPlus i / pMinus i) * pMinus k ^ (-max (-b k i) 0) * pPlus k ^ (max (b k i) 0)) →
    ∀ i, pPlus' i / pMinus' i =
      if i = k then (pPlus k / pMinus k)⁻¹ else
        p k ^ b k i * (pPlus i / pMinus i) * (pPlus k / pMinus k) ^ (max (b k i) 0) *
          (op 1 (pPlus k / pMinus k)) ^ (-b k i) := by
  sorry

end OMA.S_arxiv_2611_34294