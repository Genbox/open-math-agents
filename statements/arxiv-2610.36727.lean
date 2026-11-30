import Mathlib

/-!
# Finite Fields: Root Sets, Frobenius, and Algebraic Structure

Source: https://arxiv.org/abs/2610.36727, Proposition 1.6.
Authors: Hongfeng Wu and Li Zhu.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Every element of a finite field of order Q satisfies a^Q = a.
-/
namespace OMA.S_arxiv_2610_36727

theorem main : ∀ (K : Type*) [Field K] [Fintype K] (a : K),
    a ^ Fintype.card K = a := by
  sorry
end OMA.S_arxiv_2610_36727
