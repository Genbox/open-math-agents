import Mathlib

/-!
# An upper bound for a perturbed recurrence

Source: https://arxiv.org/abs/2611.29407, Lemma B.2.
Authors: Abhishek Chakraborty, Anton Rodomanov, Sebastian U. Stich and Angelia Nedić.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

A nonnegative sequence satisfying the stated one-step inequality stays below
its initial threshold plus the accumulated nonnegative errors.
-/

namespace OMA.S_arxiv_2611_29407

theorem main : ∀ (γ e : ℕ → ℝ) (V a : ℝ),
    0 < V → 0 < a → (∀ k, 0 ≤ γ k) → (∀ k, 0 ≤ e k) →
    γ 0 ≤ V →
    (∀ k, γ (k+1) - γ k ≤ a * max (V - γ (k+1)) 0 + e k) →
    ∀ k, 1 ≤ k → γ k ≤ V + ∑ i ∈ Finset.range k, e i := by
  sorry

end OMA.S_arxiv_2611_29407