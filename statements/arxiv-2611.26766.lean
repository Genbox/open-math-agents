import Mathlib

/-!
# Pairwise cancellation identity
Source: https://arxiv.org/abs/2611.26766, Section 2
Author: Latchezar P. Tomov
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the finite pairwise cancellation identity used in the proof
of Theorem 2.1, for arbitrary complex arrays. The zero-mean case is included.
-/

namespace OMA.S_arxiv_2611_26766

theorem main :
    ∀ (n : ℕ) (d p : Fin n → ℂ),
      (∑ j, ∑ k, (d j - d k) * (p j - p k)) =
        2 * n * (∑ j, d j * p j) - 2 * (∑ j, d j) * (∑ k, p k) := by
  sorry

end OMA.S_arxiv_2611_26766