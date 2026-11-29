import Mathlib

/-!
# Determinant of a rank-two update

Source: https://arxiv.org/abs/2611.33667, Lemma 2.1, by Roman Le Lan
and Keqin Liu.

The determinant after two rank-one updates to an invertible complex
matrix is its original determinant times an explicit quadratic expression.
The pairing uses ordinary transpose.
-/

namespace OMA.S_arxiv_2611_33667

open Matrix

noncomputable def pairing {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : ι → ℂ) : ℂ :=
  dotProduct u (A⁻¹ *ᵥ v)

theorem main :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
      (u v : ι → ℂ) (a b : ℂ), A.det ≠ 0 →
      (A + a • Matrix.vecMulVec u u + b • Matrix.vecMulVec v v).det =
        A.det * ((1 + a * pairing A u u) * (1 + b * pairing A v v) -
          a * b * pairing A u v * pairing A v u) := by
  sorry

end OMA.S_arxiv_2611_33667