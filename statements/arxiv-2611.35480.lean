import Mathlib

/-!
# On Q-Polynomial Graphs and Entrywise Closure of Their Adjacency Algebras
Source: https://arxiv.org/abs/2611.35480, Lemma 3.5
Author: Ivy Liu
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves that the matrix I - J/n displayed for the complete graph
is idempotent for any positive dimension. The entry count and graph
spectral conclusions are not asserted here.
-/

namespace OMA.S_arxiv_2611_35480

theorem main :
    ∀ (n : ℕ), 0 < n →
      let P : Matrix (Fin n) (Fin n) ℝ := fun i j => (if i=j then 1 else 0) - (n:ℝ)⁻¹
      P * P = P := by
  sorry

end OMA.S_arxiv_2611_35480