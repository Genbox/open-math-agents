import Mathlib

/-!
# Coprime Carmichael products with a common modulus

Source: https://arxiv.org/abs/2611.33446, Lemma 4, by Jon Grantham,
Andrew Shallue, and Jonathan Webster.

Two coprime Carmichael numbers have a Carmichael product if both
are one modulo a common modulus divisible by every prime divisor
minus one. Carmichael numbers are defined by the Korselt criterion.
-/

namespace OMA.S_arxiv_2611_33446

def Carmichael (n : ℕ) : Prop :=
  1 < n ∧ ¬n.Prime ∧ Squarefree n ∧
    ∀ p, p.Prime → p ∣ n → p - 1 ∣ n - 1

theorem main :
    ∀ n m L : ℕ, 0 < L → Carmichael n → Carmichael m → n.Coprime m →
      L ∣ n - 1 → L ∣ m - 1 →
      (∀ p, p.Prime → p ∣ n → p - 1 ∣ L) →
      (∀ p, p.Prime → p ∣ m → p - 1 ∣ L) →
      Carmichael (n * m) := by
  sorry

end OMA.S_arxiv_2611_33446