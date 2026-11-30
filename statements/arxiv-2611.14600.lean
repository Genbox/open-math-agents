import Mathlib

/-!
# Love's universal invariants for gcd(n^k - 1, n! - 1)

Source: https://arxiv.org/abs/2611.14600, Theorem 3.5 (due to J. Love); author: Marco Ripa.

An integer `n ≥ 2` is a *universal invariant* for an odd prime `p` if
`gcd(n^(p*m) - 1, n! - 1) > 1` for every integer `m ≥ 1` (Definition 3.1).
Theorem 3.5: for a prime `p ≥ 5` and any prime divisor `q` of `(2^p + 1)/3`,
the integer `n = q - 2` is a universal invariant for `p`; more precisely `q` divides
`gcd(n^(p*m) - 1, n! - 1)` for every `m ≥ 1`.

Covered: the full statement of Theorem 3.5 (the definition is stated as `IsUniversalInvariant`;
the divisibility by `q` is included as the second conjunct). Not covered: the rest of the paper
(Corollary 3.6, the cardinality bound for the sets `S_k`).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_14600

/-- Definition 3.1: `n` is a universal invariant for `p`. -/
def IsUniversalInvariant (p n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → 1 < Nat.gcd (n ^ (p * m) - 1) (Nat.factorial n - 1)

/-- Theorem 3.5 (Love). -/
theorem main : ∀ p q : ℕ, p.Prime → 5 ≤ p → q.Prime → q ∣ (2 ^ p + 1) / 3 →
    IsUniversalInvariant p (q - 2) ∧
      ∀ m : ℕ, 1 ≤ m →
        q ∣ Nat.gcd ((q - 2) ^ (p * m) - 1) (Nat.factorial (q - 2) - 1) := by
  sorry

end OMA.S_arxiv_2611_14600
