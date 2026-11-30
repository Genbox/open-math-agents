import Mathlib

/-!
# Annihilating operators for Erlang-convolution families in ruin models

Source: https://arxiv.org/abs/2611.01892, Section 3 (Lemma 1 and Lemma 3: `N_k J_k = φ`, `N_k' I_k = φ`)
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

In the paper, `J_k` and `I_k` are the convolutions of a function `φ` with the Erlang densities
(`J_k(u) = e^{-u/θ} (θ^k (k-1)!)⁻¹ ∫_0^u φ(z) (u-z)^{k-1} e^{z/θ} dz`, `I_k(u)` its mirror image on
`(u, ∞)`), with `J_0 = I_0 = φ`. Lemma 1 gives the one-step relations
`θ J_k' = J_{k-1} - J_k` and `θ I_k' = I_k - I_{k-1}` (`k ≥ 1`), and Lemma 3 (proved by telescoping)
says that the constant-coefficient operators
`N_k = (1 + θ D)^k = ∑_{n=0}^k C(k,n) θ^n D^n` and `N_k' = (1 - θ D)^k = ∑_{n=0}^k (-1)^n C(k,n) θ^n D^n`
annihilate the families: `N_k J_k = φ` and `N_k' I_k = φ`.

What is formalized: Lemma 3 for an arbitrary family of smooth functions `J_k, I_k : ℝ → ℝ`
(`k ∈ ℕ`) satisfying the one-step relations of Lemma 1 for all real `u` (instead of `u > 0`) and
`θ > 0`. The relations are taken as hypotheses (Lemma 1, an integral computation, is not
reproved), so the statement applies in particular to the paper's `J_k, I_k` once they are smooth
and satisfy Lemma 1. `D^n` is `iteratedDeriv n`; the conclusion is the identity of the paper,
with `φ = J 0 = I 0`.
-/

namespace OMA.S_arxiv_2611_01892

open Finset

/-- Lemma 3 of the paper in the abstract form described above. -/
theorem main : ∀ (θ : ℝ), 0 < θ →
    ∀ (J I : ℕ → ℝ → ℝ),
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (J k)) →
      (∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (I k)) →
      (∀ k u, θ * deriv (J (k + 1)) u = J k u - J (k + 1) u) →
      (∀ k u, θ * deriv (I (k + 1)) u = I (k + 1) u - I k u) →
      ∀ k u,
        ∑ n ∈ range (k + 1), (k.choose n : ℝ) * θ ^ n * iteratedDeriv n (J k) u = J 0 u ∧
        ∑ n ∈ range (k + 1), (-1 : ℝ) ^ n * (k.choose n : ℝ) * θ ^ n * iteratedDeriv n (I k) u
          = I 0 u := by
  sorry

end OMA.S_arxiv_2611_01892
