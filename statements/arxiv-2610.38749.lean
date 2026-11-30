import Mathlib

/-!
# Probability of distinct birthdays

Source: https://arxiv.org/abs/2610.38749, equation (1).
Authors: Alisson Garcia da Silva, Iarythssa Duarte de Araújo, and Francisco Márcio Barboza.

In the uniform model, the proportion of assignments with no repeated date
is the product of the successive conditional probabilities. The number of
possible dates is generalized from 365 to an arbitrary positive integer.
-/

namespace OMA.S_arxiv_2610_38749

theorem main : ∀ (d n : ℕ), 0 < d → n ≤ d →
    (Fintype.card (Fin n ↪ Fin d) : ℚ) / (d : ℚ) ^ n =
      ∏ i ∈ Finset.range n, ((d - i : ℕ) : ℚ) / (d : ℚ) := by
  sorry

end OMA.S_arxiv_2610_38749