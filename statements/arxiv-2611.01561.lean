import Mathlib

open scoped BigOperators

/-!
# Log-concavity inequality for binomially averaged coefficients

Source: https://arxiv.org/abs/2611.01561, Lemma 3.3, Leslie P. Polzer.

For a nonnegative log-concave Newton coefficient sequence with no internal
zeros, the shifted binomial sums satisfy the product inequality in Lemma 3.3.
Here the coefficient at index zero is zero, and the profile value at each
level is its zeroth shifted binomial sum.
-/

namespace OMA.S_arxiv_2611_01561

noncomputable def shiftedBinomial (u : ℕ → ℝ) (l i : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (l + 1), (l.choose h : ℝ) * u (i + h)

theorem main : ∀ (u : ℕ → ℝ), u 0 = 0 → (∀ k, 0 ≤ u k) →
    (∀ k, u k * u (k + 2) ≤ u (k + 1)^2) →
    (∀ a b c : ℕ, a ≤ b → b ≤ c → 0 < u a → 0 < u c → 0 < u b) →
    ∀ i j l : ℕ, 1 ≤ i → 1 ≤ j →
      shiftedBinomial u (l + 1) 0 * shiftedBinomial u l (i + j) ≤
        shiftedBinomial u l i * shiftedBinomial u (l + 1) j := by
  sorry

end OMA.S_arxiv_2611_01561