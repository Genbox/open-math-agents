import Mathlib

/-!
# Prime divisors in three sporadic group orders

Source: https://mathoverflow.net/questions/51484

Among the first twenty prime numbers, the lists of prime divisors given
for the three group orders cover all except 53 and 61.
-/

namespace OMA.S_mo_51484

def monster : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}
def janko : Finset ℕ := {2, 3, 5, 7, 11, 23, 29, 31, 37, 43}
def lyons : Finset ℕ := {2, 3, 5, 7, 11, 31, 37, 67}

theorem main : ∀ p : ℕ, Nat.Prime p → p ≤ 71 →
    (p ∈ monster ∪ janko ∪ lyons ↔ p ≠ 53 ∧ p ≠ 61) := by
  sorry

end OMA.S_mo_51484