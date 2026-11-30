import Mathlib

/-!
# A two-step maximum recurrence
Source: https://arxiv.org/abs/2611.32669, Lemma 13
Authors: Luv Barnwal, Yuda Chen, Eon Lee, Eyvindur Palsson,
Braiden Pulver, Steven Senger
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The recurrence solution in Lemma 13 is formalized for a real-valued
sequence satisfying the paper's two-step recurrence. The following
consequence about the reciprocal sequence is not included.
-/

namespace OMA.S_arxiv_2611_32669

theorem main :
  ∀ (u : ℕ → ℝ) (b : ℕ), 1 ≤ b →
    (∀ r : ℕ, b + 2 ≤ r → u r = max ((r : ℝ) - 1) (u (r-2) + 1)) →
    ∀ j : ℕ, 1 ≤ j →
      u (b + 2*j) = max ((b : ℝ) + 2*j - 1) (u b + j) := by
  sorry

end OMA.S_arxiv_2611_32669