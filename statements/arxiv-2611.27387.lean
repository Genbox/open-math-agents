import Mathlib

/-!
# Separation of dyadic points and third-points
Source: https://arxiv.org/abs/2611.27387, Lemma 5.1
Author: Angel Lorenzo
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the stated lower bound for the distance between a dyadic
point and a first or second third-point of a dyadic interval. Integer
numerators are allowed without an interval restriction.
-/

namespace OMA.S_arxiv_2611_27387

theorem main :
    ∀ (J m : ℤ) (n k : ℕ) (s : ℤ), (s = 1 ∨ s = 2) →
      1 / (3 * (2:ℝ)^(max n k)) ≤
        |(J:ℝ)/(2:ℝ)^n - ((m:ℝ)+(s:ℝ)/3)/(2:ℝ)^k| := by
  sorry

end OMA.S_arxiv_2611_27387