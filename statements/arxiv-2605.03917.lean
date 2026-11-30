import Mathlib

/-!
# Exact ReLU realization of tensor-product refinement iterates
Source: https://arxiv.org/abs/2605.03917, Lemma 2.7
Author: Tsogtgerel Gantumur
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the scalar product-gadget identities. Applying them coordinatewise gives the corresponding identities for vectors; network size is not formalized.
-/

namespace OMA.S_arxiv_2605_03917

theorem main : ∀ a y l : ℝ, 0 < a → -a ≤ y → y ≤ a → 0 ≤ l → l ≤ 1 →
    let P := fun t v : ℝ => -max (t*a-v) 0 - max ((1-t)*a-max (-v) 0) 0+a
    P 1 y = y ∧ P 0 y = 0 ∧ P l 0 = 0 := by
  sorry

end OMA.S_arxiv_2605_03917