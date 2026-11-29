import Mathlib

/-!
# Three divisibility tests for a cubic Carmichael candidate

Source: https://arxiv.org/abs/2611.24275, Lemma 2, by Jean Lucien
Randrianantenaina and Ali K. Uncu.

The numbers 27 times a power of two plus one have no factor 3 or 17,
and have a factor 5 exactly in one residue class of exponents.
-/

namespace OMA.S_arxiv_2611_24275

def candidate (n : ℕ) : ℕ := 27 * 2 ^ n + 1

theorem main : ∀ n : ℕ, (¬ 3 ∣ candidate n) ∧
    (5 ∣ candidate n ↔ n % 4 = 1) ∧ ¬ 17 ∣ candidate n := by
  sorry

end OMA.S_arxiv_2611_24275