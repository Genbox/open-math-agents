import Mathlib

/-!
# The two finite Pierce representations

Source: https://arxiv.org/abs/2611.10081, Proposition 2.1, equation (2.2), Min Woong Ahn.

The finite Pierce value is unchanged when the final digit is replaced
by the pair consisting of its predecessor and the original digit.
-/

namespace OMA.S_arxiv_2611_10081

/-- A finite alternating Engel expansion, evaluated from its first digit. -/
def pierceValue : List ℕ → ℚ
  | [] => 0
  | d :: ds => (1 - pierceValue ds) / (d : ℚ)

theorem main :
    ∀ (prefixDigits : List ℕ) (last : ℕ),
      2 ≤ last →
      (prefixDigits ++ [last - 1, last]).Pairwise (· < ·) →
      pierceValue (prefixDigits ++ [last - 1, last]) =
        pierceValue (prefixDigits ++ [last]) := by
  sorry

end OMA.S_arxiv_2611_10081