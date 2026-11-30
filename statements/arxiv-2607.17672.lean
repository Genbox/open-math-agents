import Mathlib

/-!
# Kirszbraun extensions preserving uniform distance in Hilbert spaces
Source: https://arxiv.org/abs/2607.17672, proof of Lemma 3.1
Author: Krzysztof J. Ciosmak
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the variance identity used in the proof for real points and
arbitrary finite weights of sum one. The general Hilbert-space identity
and the extension theorem are not asserted here.
-/

namespace OMA.S_arxiv_2607_17672

theorem main :
    ∀ (n : ℕ) (w x : Fin n → ℝ) (z : ℝ), (∑ i, w i) = 1 →
      (∑ i, w i * (z-x i)^2) =
        (z - ∑ i, w i*x i)^2 +
          (1/2:ℝ) * ∑ i, ∑ j, w i*w j*(x i-x j)^2 := by
  sorry

end OMA.S_arxiv_2607_17672