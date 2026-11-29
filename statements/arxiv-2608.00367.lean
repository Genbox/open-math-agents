import Mathlib

/-!
# Sylvester's determinant identity

Source: https://arxiv.org/abs/2608.00367, Theorem 3.1.

For rectangular matrices over a field, the determinant of the identity plus
their product is unchanged by reversing the order of multiplication.
-/

namespace OMA.S_arxiv_2608_00367

theorem main : ∀ (F : Type) [Field F] (m n : ℕ) (X : Matrix (Fin m) (Fin n) F)
    (Y : Matrix (Fin n) (Fin m) F),
    Matrix.det (1 + X * Y) = Matrix.det (1 + Y * X) := by
  sorry

end OMA.S_arxiv_2608_00367