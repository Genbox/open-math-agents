import Mathlib

/-!
# An exact finite-sum identity for sums of cubed central binomial coefficients

Source: https://arxiv.org/abs/2610.34160, Lemma 2.2 (equation (2.7)).
Author: Yuqi Liu, "Finite-sum identities and supercongruences for cubes of Catalan numbers".
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

With `a_k = binom(2k, k)^3 / 16^k` and, for `m ≥ 0`,
`A = ∑_{k=0}^m a_k`, `B = ∑_{k=0}^m k a_k`, `T = ∑_{k=0}^m a_k / (k + 1)`,
the paper proves, for `p = 2m + 1`,
`A T - A² - 3 B² = p³ a_m ∑_{k=0}^m a_k (1 / (m + k + 1) - 1 / (m + 1))`.
In the paper `p` is an odd prime and `m = (p - 1) / 2`; the identity is an exact identity of
rational numbers, so here it is stated for every natural `m` with `p = 2 m + 1`
(this contains the paper's case). This is the key identity behind Proposition 2.3,
`A T - A² - 3 B² ≡ p² (mod p³)`, which is not formalized here.
-/

namespace OMA.S_arxiv_2610_34160

/-- `a_k = binom(2k, k)^3 / 16^k`. -/
def a (k : ℕ) : ℚ := (((2 * k).choose k : ℕ) : ℚ) ^ 3 / 16 ^ k

/-- `A = ∑_{k ≤ m} a_k`. -/
def A (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), a k

/-- `B = ∑_{k ≤ m} k a_k`. -/
def B (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), (k : ℚ) * a k

/-- `T = ∑_{k ≤ m} a_k / (k + 1)`. -/
def T (m : ℕ) : ℚ := ∑ k ∈ Finset.range (m + 1), a k / ((k : ℚ) + 1)

theorem main :
    ∀ m : ℕ, A m * T m - A m ^ 2 - 3 * B m ^ 2 =
      (2 * (m : ℚ) + 1) ^ 3 * a m *
        ∑ k ∈ Finset.range (m + 1), a k * (1 / ((m : ℚ) + k + 1) - 1 / ((m : ℚ) + 1)) := by
  sorry

end OMA.S_arxiv_2610_34160
