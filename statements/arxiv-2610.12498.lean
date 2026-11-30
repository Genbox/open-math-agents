import Mathlib

/-!
# Signs of two quadratic discriminants
Source: https://arxiv.org/abs/2610.12498, Lemma 10.2
Author: Patrick Lawless
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

Lemma 10.2 is expressed using the coefficients of a real quadratic and the
two discriminant formulas from Lemma 10.1. Opposite signs are written as
the disjunction of the two strict sign patterns.
-/

namespace OMA.S_arxiv_2610_12498

theorem main :
    ∀ a₀ a₁ a₂ : ℝ,
      let D := a₁^2 - 4*a₀*a₂
      let E := a₁^2 - 8*a₀*a₂
      (D < 0 → E < D ∧ E < 0) ∧
      (((D < 0 ∧ 0 < E) ∨ (E < 0 ∧ 0 < D)) ↔ E < 0 ∧ 0 < D) := by
  sorry

end OMA.S_arxiv_2610_12498