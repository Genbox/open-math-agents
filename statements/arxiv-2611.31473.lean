import Mathlib

open scoped Matrix

/-!
# Rank of an augmented matrix after a rank-one update

Source: https://arxiv.org/abs/2611.31473, Lemma 2.3, Debajyoti De De.

An outer-product update by a vector already present as the appended column
preserves the rank. The same rank is obtained by transposing the augmented
matrix, which appends the transpose of the vector as a row.
-/

namespace OMA.S_arxiv_2611_31473

def column {K m : Type} (u : m → K) : Matrix m (Fin 1) K :=
  fun i _ => u i

theorem main : ∀ (K m n : Type) [Field K] [Fintype m] [Fintype n]
    (X : Matrix m n K) (u : m → K) (v : n → K),
    (Matrix.fromCols (X + Matrix.vecMulVec u v) (column u)).rank =
      (Matrix.fromCols X (column u)).rank ∧
    (Matrix.fromCols X (column u)).rank =
      (Matrix.fromRows Xᵀ (column u)ᵀ).rank := by
  sorry

end OMA.S_arxiv_2611_31473