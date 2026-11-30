import Mathlib

/-!
# Carmichael numbers of the form `(d + 1)(3d + 1)(4d + 1)`

Source: https://arxiv.org/abs/2610.24042, Theorem 1
(A Note on Carmichael Numbers of the form N = (d + 1)(3d + 1)(4d + 1), H. Bensella)
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

A Carmichael number is a composite positive integer `N` with `a ^ (N - 1) ≡ 1 (mod N)` for every
integer `a` coprime to `N`. Theorem 1: let `d` be a positive even integer such that `d + 1`,
`3d + 1`, `4d + 1` are all prime. Then `N = (d + 1)(3d + 1)(4d + 1)` is a Carmichael number if and
only if `d ≡ 4 (mod 12)`.

Formalization notes: Carmichael numbers are defined by the Fermat property above (not by Korselt's
criterion), exactly as in the paper's introduction. The theorem is stated in full for all positive
even `d` with the three primality hypotheses. The paper's second result (the case `d = 2^m` gives
only `1105`) is not covered.
-/

namespace OMA.S_arxiv_2610_24042

/-- `N` is a Carmichael number: composite, and `a ^ (N - 1) ≡ 1 (mod N)` for all `a` coprime to `N`. -/
def IsCarmichael (N : ℕ) : Prop :=
  1 < N ∧ ¬ N.Prime ∧ ∀ a : ℕ, Nat.Coprime a N → a ^ (N - 1) ≡ 1 [MOD N]

theorem main : ∀ d : ℕ, 0 < d → Even d → (d + 1).Prime → (3 * d + 1).Prime → (4 * d + 1).Prime →
    (IsCarmichael ((d + 1) * (3 * d + 1) * (4 * d + 1)) ↔ d % 12 = 4) := by
  sorry

end OMA.S_arxiv_2610_24042
