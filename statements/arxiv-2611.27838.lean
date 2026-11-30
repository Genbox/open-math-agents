import Mathlib

/-!
# Complex orthogonal unitary matrices
Source: https://arxiv.org/abs/2611.27838, Lemma 5.3
Authors: Gaofeng Huang, Phan Quoc Bao Tran
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

For a complex special orthogonal matrix, being unitary is equivalent to
all entries being real. Real entries are expressed by vanishing imaginary
parts.
-/

namespace OMA.S_arxiv_2611_27838

theorem main :
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    A.det = 1 → A.transpose * A = 1 →
    (A.conjTranspose * A = 1 ↔ ∀ i j, (A i j).im = 0) := by
  sorry

end OMA.S_arxiv_2611_27838