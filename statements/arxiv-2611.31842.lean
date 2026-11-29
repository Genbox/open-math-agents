import Mathlib

/-!
# Moments of the cumulative distribution function of an unfair multi-state die

Source: https://arxiv.org/abs/2611.31842, Theorem 2.5 (Analytic properties of distributions
associated with multi-state Random Number Generators).
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

A `q`-sided die with face probabilities `p₀, …, p_{q-1}` (each `< 1`, sum `1`) is tossed
infinitely often, `X = ∑ xᵢ q^{-i}`, and `F(x) = P[X ≤ x]`. By Theorem 1.1 of the paper (quoting
Theorem 1 of [PAM+25]) `F` is continuous and satisfies, for `ℓ = 0, …, q-1` and
`ℓ/q ≤ x ≤ (ℓ+1)/q`,
`F(x) = (p₀ + ⋯ + p_{ℓ-1}) + p_ℓ F(qx - ℓ)`.
Theorem 2.5 computes `I_k(q) = ∫₀¹ x^k F(x) dx` recursively:
`I_k = (q^{k+1} - 1)⁻¹ ∑_ℓ [ (p₀+⋯+p_{ℓ-1}) ((ℓ+1)^{k+1} - ℓ^{k+1})/(k+1)
        + p_ℓ ∑_{i=1}^{k} C(k,i) ℓ^i I_{k-i} ]`
(the inner sum vanishes for `k = 0`; the `ℓ = 0` term contributes nothing to it).

Formalization notes: `F` is the continuous function on `[0,1]` satisfying the recursion of
Theorem 1.1 (this characterizes the die's CDF; it is the unique such function), so the statement
quantifies over every continuous solution of the recursion rather than constructing the infinite
product measure. The inner sum is written with the reflected index `i ↦ k - i`, i.e.
`∑_{i<k} C(k,i) ℓ^{k-i} I_i`, which is the same sum.
-/

namespace OMA.S_arxiv_2611_31842

/-- `I_k = ∫₀¹ x^k F(x) dx`. -/
noncomputable def mom (F : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ k * F x

theorem main : ∀ (q : ℕ), 2 ≤ q → ∀ p : ℕ → ℝ,
    (∀ j, j < q → 0 ≤ p j ∧ p j < 1) → ∑ j ∈ Finset.range q, p j = 1 →
    ∀ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 1) →
    (∀ ℓ : ℕ, ℓ < q → ∀ x ∈ Set.Icc ((ℓ : ℝ) / q) (((ℓ : ℝ) + 1) / q),
      F x = ∑ j ∈ Finset.range ℓ, p j + p ℓ * F (q * x - ℓ)) →
    ∀ k : ℕ, mom F k =
      (∑ ℓ ∈ Finset.range q,
        ((∑ j ∈ Finset.range ℓ, p j) * ((((ℓ : ℝ) + 1) ^ (k + 1) - (ℓ : ℝ) ^ (k + 1)) / (k + 1))
          + p ℓ * ∑ i ∈ Finset.range k, (k.choose i : ℝ) * (ℓ : ℝ) ^ (k - i) * mom F i))
        / ((q : ℝ) ^ (k + 1) - 1) := by
  sorry

end OMA.S_arxiv_2611_31842
