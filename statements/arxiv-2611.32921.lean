import Mathlib

/-!
# Submatrices of totally positive matrices
Source: https://arxiv.org/abs/2611.32921, Proposition 2.2
Authors: Xi Chen, Sihao Tang
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The finite-matrix form of Proposition 2.2 is formalized. Total positivity
means nonnegative determinants for all square submatrices with strictly
increasing row and column indices.
-/

namespace OMA.S_arxiv_2611_32921

def TotallyPositive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (k : ℕ) (i j : Fin k → Fin n), StrictMono i → StrictMono j →
    0 ≤ (A.submatrix i j).det

theorem main :
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin m → Fin n),
    TotallyPositive A → StrictMono r → StrictMono c →
    TotallyPositive (A.submatrix r c) := by
  sorry

end OMA.S_arxiv_2611_32921