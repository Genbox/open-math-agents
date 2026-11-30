import Mathlib

/-!
# The valuation descent for sums of two odd powers

Source: https://arxiv.org/abs/2611.29398, Lemma 3.1 (Explicit exponent bounds for sums of
consecutive powers, A. Pinter).

Let `a, b` be coprime positive integers of opposite parity, `m` a positive odd integer, and put
`A = a + b`, `B = (a^m + b^m) / A`, and `d = D_m(A) = ∏_{q ∣ gcd(m, A)} q^{v_q(m)}` (the product of
the full `q`-primary parts of `m` over the primes `q` dividing `gcd(m, A)`). The lemma says that
`d` divides `B`, that `gcd(d A, B / d) = 1`, and that for every `n ≥ 2` the equation
`a^m + b^m = y^n` (with `y` a positive integer) holds if and only if there are coprime positive
odd integers `u, v` with `d A = u^n`, `B = d v^n`, `y = u v`.

All of this is stated here in full (divisibility, coprimality, and the equivalence).
-/

namespace OMA.S_arxiv_2611_29398

/-- `D_m(A)`: the product over the primes `q` dividing `gcd(m, A)` of `q ^ v_q(m)`. -/
def D (m A : ℕ) : ℕ := ∏ q ∈ (Nat.gcd m A).primeFactors, q ^ (m.factorization q)

theorem main : ∀ a b m : ℕ, 0 < a → 0 < b → Nat.Coprime a b → (a % 2 ≠ b % 2) →
    0 < m → m % 2 = 1 →
    D m (a + b) ∣ (a ^ m + b ^ m) / (a + b) ∧
    Nat.Coprime (D m (a + b) * (a + b)) (((a ^ m + b ^ m) / (a + b)) / D m (a + b)) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ y : ℕ, 0 < y →
      (a ^ m + b ^ m = y ^ n ↔
        ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime u v ∧ u % 2 = 1 ∧ v % 2 = 1 ∧
          D m (a + b) * (a + b) = u ^ n ∧
          (a ^ m + b ^ m) / (a + b) = D m (a + b) * v ^ n ∧ y = u * v) := by
  sorry

end OMA.S_arxiv_2611_29398
