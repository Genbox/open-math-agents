import Mathlib

/-!
# A bound for one-component network weights

Source: https://arxiv.org/abs/2611.32460, Lemma 9.1.
Author: Miquel Pons Viver.

The ratio of the one-component weight at arity `d` and index `j` to the
number of binary resolutions at `d,b` is at most `3^(d+b-3) * (b-1)!`.
The weights are specified by the initial values and recurrence (5.2) and
the monotonicity in arity established by the leaf insertion in Lemma 5.3.
The formalization proves the numerical inequality from those properties.
-/

namespace OMA.S_arxiv_2611_32460

open scoped BigOperators

def oddProd (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range n, (2 * (i : ℚ) + 1)

def HasWeightRecurrence (w : ℕ → ℕ → ℚ) : Prop :=
  (∀ c, 1 ≤ c → w c 0 = oddProd (c - 1)) ∧
  (∀ c, 1 ≤ c → w c 1 = ((c - 1 : ℕ) : ℚ) * oddProd (c - 1)) ∧
  (∀ c j, 2 ≤ j → j ≤ c →
    w c j = ((c + j - 2 : ℕ) : ℚ) * w c (j - 1) +
      ((j - 1 : ℕ) : ℚ) * w c (j - 2) +
      (1 / 2) * ∑ i ∈ Finset.Ico 1 j,
        ((j - 1).choose i : ℚ) * oddProd i *
          (w (c - i) (j - 1 - i) - w (c + 1 - i) (j - 1 - i))) ∧
  (∀ c j, j ≤ c → w c j ≤ w (c + 1) j)

def binaryResolutions (d b : ℕ) : ℚ :=
  ((d + b - 2).factorial : ℚ) /
    ((2 : ℚ) ^ (b - 1) * ((b - 1).factorial : ℚ))

theorem main :
    ∀ (w : ℕ → ℕ → ℚ), HasWeightRecurrence w →
    ∀ d b j : ℕ, 2 ≤ d → 1 ≤ b → b ≤ d → j ≤ b →
      w d j / binaryResolutions d b ≤ (3 : ℚ) ^ (d + b - 3) * ((b - 1).factorial : ℚ) := by
  sorry

end OMA.S_arxiv_2611_32460