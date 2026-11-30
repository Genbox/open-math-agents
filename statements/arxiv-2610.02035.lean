import Mathlib

/-!
# A finite product inequality
Source: https://arxiv.org/abs/2610.02035, Lemma 6.5
Author: Teng Zhang
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This states the inequality of Lemma 6.5 in terms of the positive moduli of
the complex variables. The summand is `(1/u)-u`, equal to the modulus of
the corresponding reciprocal-minus-conjugate expression when `0<u≤1`.
-/

namespace OMA.S_arxiv_2610_02035

theorem main :
    ∀ (s : Finset ℕ) (u : ℕ → ℝ),
      (∀ i ∈ s, 0 < u i ∧ u i ≤ 1) →
      (∏ i ∈ s, u i) * (∑ i ∈ s, ((u i)⁻¹ - u i)) ≤
        1 - (∏ i ∈ s, u i)^2 := by
  sorry

end OMA.S_arxiv_2610_02035