import Mathlib

/-!
# Posinormality and the Root Problem
Source: https://arxiv.org/abs/2601.07203, Section 5
Authors: C. S. Kubrusly and H. M. Stankovic
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

We formalize the displayed three-by-three example: its square is nonzero and commutes with its transpose, while the original matrix does not. The normaloid assertion and infinite-dimensional results are not covered.
-/

namespace OMA.S_arxiv_2601_07203

def T : Matrix (Fin 3) (Fin 3) ℚ := !![1,0,0; 0,0,1; 0,0,0]

theorem main : T^2 ≠ 0 ∧ (T^2).transpose * T^2 = T^2 * (T^2).transpose ∧ T.transpose*T ≠ T*T.transpose := by
  sorry

end OMA.S_arxiv_2601_07203