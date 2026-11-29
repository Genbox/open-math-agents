import Mathlib

/-!
# Pure periodicity for a reversible second-order recurrence

Source: https://arxiv.org/abs/2611.01029, Remark 3.7, Evan M. O'Dorney.

The recurrence in (1.10) is periodic from its initial terms modulo
every positive modulus if its second coefficient is 1 or -1. In
particular, there is a least positive index at which the modulus
divides the term, called the rank of apparition.
-/

namespace OMA.S_arxiv_2611_01029

def term (a b : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a * term a b (n + 1) + b * term a b n

theorem main : ∀ (a b : ℤ) (d : ℕ), (b = 1 ∨ b = -1) → 0 < d →
    (∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, (term a b (n + m) : ZMod d) = term a b n) ∧
    ∃ m : ℕ, 0 < m ∧ (d : ℤ) ∣ term a b m ∧
      ∀ k : ℕ, 0 < k → (d : ℤ) ∣ term a b k → m ≤ k := by
  sorry

end OMA.S_arxiv_2611_01029