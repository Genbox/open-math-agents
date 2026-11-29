import Mathlib

/-!
# The partition-code size as a coefficient of a power series

Source: https://arxiv.org/abs/2611.28776v2, Lemma II.4.
Author: Yeow Meng Chee.

For a pair in the real relaxation, the code size is the coefficient of
degree n of the right polynomial. It also equals minus the coefficient of
degree n of (1 - qX)/(1 - L). The quotient is interpreted in real formal
power series, and the congruence of the defining products is expressed
as agreement of their coefficients through degree n.
-/

namespace OMA.S_arxiv_2611_28776

open scoped PowerSeries

structure FeasiblePair (n : ℕ) (q : ℝ) where
  left : Polynomial ℝ
  right : Polynomial ℝ
  leftDegree : left.natDegree ≤ n - 1
  rightDegree : right.natDegree ≤ n
  leftConstant : left.coeff 0 = 0
  rightConstant : right.coeff 0 = 0
  leftNonnegative : ∀ i, 0 ≤ left.coeff i
  rightNonnegative : ∀ i, 0 ≤ right.coeff i
  rightLinearPositive : 0 < right.coeff 1
  leftLinearDominates : right.coeff 1 ≤ left.coeff 1
  definingCongruence : ∀ j ≤ n,
    PowerSeries.coeff j ((1 - (left : ℝ⟦X⟧)) * (1 - (right : ℝ⟦X⟧))) =
      PowerSeries.coeff j (1 - PowerSeries.C q * PowerSeries.X)

def codeSize {n : ℕ} {q : ℝ} (P : FeasiblePair n q) : ℝ :=
  P.right.coeff n

theorem main :
    ∀ (n : ℕ) (q : ℝ), 2 ≤ n → ∀ (P : FeasiblePair n q),
      codeSize P =
        -PowerSeries.coeff n ((1 - PowerSeries.C q * PowerSeries.X) *
          (1 - (P.left : ℝ⟦X⟧))⁻¹) := by
  sorry

end OMA.S_arxiv_2611_28776