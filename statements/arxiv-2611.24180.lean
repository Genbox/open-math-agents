import Mathlib

/-!
# Maximum minus average bound
Source: https://arxiv.org/abs/2611.24180, proof of Lemma 3.1
Authors: Shengzhe Lu and Fayou Zhao
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This is the finite averaging estimate in the proof of Lemma 3.1. A maximum
is indexed by zero, and all other values are bounded below by the minimum.
The graph maximal operator and the resulting oscillation bound are not formalized.
-/

namespace OMA.S_arxiv_2611_24180

theorem main :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℝ) (m : ℝ),
      (∀ i, m ≤ f i) →
      f 0 - (∑ i, f i) / (n + 1 : ℝ) ≤
        (n : ℝ) / (n + 1 : ℝ) * (f 0 - m) := by
  sorry

end OMA.S_arxiv_2611_24180