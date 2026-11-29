import Mathlib

/-!
# Nilpotent tridiagonal matrices with entries in {-1, 0, 1}

Source: https://arxiv.org/abs/2611.28952, Section 1 (consequence of Theorem 1.1 and Corollary 1.2).
Author: Marcel Blattner.

The paper classifies the nilpotent tridiagonal `n x n` matrices with all entries in `{-1, 0, 1}`
and deduces that their number begins `1, 9, 73, 585, 4809, 39113`.

Formalization notes: `IsTriBohemian n M` says that the integer matrix `M` has all entries in
`{-1, 0, 1}` and is tridiagonal (entries with `|i - j| > 1` vanish). The statement below
is the counting claim for the sizes `n = 1, 2, 3`: the number of nilpotent such matrices
(`IsNilpotent` in the matrix ring over `Z`) is `1, 9, 73`. The general classification and the
remaining values `585, 4809, 39113` are not covered.
-/

namespace OMA.S_arxiv_2611_28952

/-- Integer `n x n` tridiagonal matrix with entries in `{-1, 0, 1}`. -/
def IsTriBohemian (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
  (∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → M i j = 0)

/-- Number of nilpotent tridiagonal `n x n` matrices with entries in `{-1, 0, 1}`. -/
noncomputable def nilpotentCount (n : ℕ) : ℕ :=
  Set.ncard {M : Matrix (Fin n) (Fin n) ℤ | IsTriBohemian n M ∧ IsNilpotent M}

theorem main : nilpotentCount 1 = 1 ∧ nilpotentCount 2 = 9 ∧ nilpotentCount 3 = 73 := by sorry

end OMA.S_arxiv_2611_28952
