import Mathlib

/-!
# Positive definiteness after a one-coordinate extension

Source: https://arxiv.org/abs/2611.27591, Lemma 1,
by Akihiro Munemasa and Guillermo Núñez Ponasso.

A complex Hermitian matrix with positive determinant is positive
definite if its principal block after omitting the last coordinate
is positive definite.
-/

open scoped ComplexOrder

namespace OMA.S_arxiv_2611_27591

theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ),
      M.IsHermitian → 0 < M.det → M.toBlocks₁₁.PosDef → M.PosDef := by
  sorry

end OMA.S_arxiv_2611_27591