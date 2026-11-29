import Mathlib

/-!
# FirstFit coloring process of random bipartite graphs and an online coloring lower bound in the random order model

Source: https://arxiv.org/abs/2610.15468, Lemma 4.2.
Authors: Yaqiao Li and Xin Li.

A nonnegative sequence bounded by a constant plus a weighted sum of its earlier values is bounded by that constant times the product of one plus the weights, and hence by the exponential of their sum. Indices are natural-number time steps.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_15468

open Finset

theorem main : ∀ (start finish : ℕ) (a k : ℕ → ℝ) (B : ℝ),
    start ≤ finish → 0 ≤ B → (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ k i) →
    (∀ t, start ≤ t → t ≤ finish → a t ≤ B + ∑ i ∈ Ico start t, k i * a i) →
    ∀ t, start ≤ t → t ≤ finish →
      a t ≤ B * ∏ i ∈ Ico start t, (1 + k i) ∧
      B * ∏ i ∈ Ico start t, (1 + k i) ≤ B * Real.exp (∑ i ∈ Ico start t, k i) := by
  sorry

end OMA.S_arxiv_2610_15468