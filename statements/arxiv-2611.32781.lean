import Mathlib

/-!
# Self-normalized summation

Source: https://arxiv.org/abs/2611.32781, Lemma 5.
Authors: Yanlin Li and Ganzhao Yuan.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

Both bounds of the lemma are stated for a nonnegative sequence. Lean indexes
its terms from zero, so the paper's B_t is the sum of the first t terms.
-/

namespace OMA.S_arxiv_2611_32781

noncomputable def partialSum (b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, b i

theorem main : ∀ (b : ℕ → ℝ) (T : ℕ),
    (∀ i, 0 ≤ b i) →
    (∑ i ∈ Finset.range T, b i / (1 + partialSum b (i + 1))) ≤ Real.log (1 + partialSum b T) ∧
    ∀ B : ℝ, (∀ i < T, b i ≤ B) →
      (∑ i ∈ Finset.range T, b i / (1 + partialSum b i)) ≤ (1 + B) * Real.log (1 + partialSum b T) := by
  sorry

end OMA.S_arxiv_2611_32781