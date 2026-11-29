import Mathlib

/-!
# A strict linear infeasibility certificate
Andrej A. Novikov, An exact certificate-based enumeration of Rolle words of
degree six, Lemma 4.1. If yᵀE=zᵀB with z nonnegative and nonzero, then
there is no g with Eg=0 and Bg>0. The finite matrices and vectors are
represented by functions on finite index types.

Source: https://arxiv.org/abs/2611.15505, Lemma 4.1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_15505

theorem main : ∀ (m n d : ℕ) (E : Fin m → Fin d → ℝ) (B : Fin n → Fin d → ℝ)
    (y : Fin m → ℝ) (z : Fin n → ℝ),
    (∀ i, 0 ≤ z i) → (∃ i, 0 < z i) →
    (∀ j, (∑ i, y i * E i j) = ∑ i, z i * B i j) →
    ¬ ∃ g : Fin d → ℝ, (∀ i, (∑ j, E i j * g j) = 0) ∧
      (∀ i, 0 < ∑ j, B i j * g j) := by sorry

end OMA.S_arxiv_2611_15505