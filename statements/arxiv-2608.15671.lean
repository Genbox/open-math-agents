import Mathlib

/-!
# New Fejér-type Inequalities Related to Hermite-Hadamard-type Inequalities and Their Applications
Source: https://arxiv.org/abs/2608.15671, Lemma 2
Author: Kuei-Lin Tseng
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

A convex function has a smaller sum at two points inside an interval
with the same midpoint; multiplication by a nonnegative weight preserves
the inequality. Convexity is assumed on the whole real line here.
-/

namespace OMA.S_arxiv_2608_15671

theorem main :
    ∀ (f : ℝ → ℝ) (A B C D w : ℝ), ConvexOn ℝ Set.univ f →
      A ≤ C → C ≤ B → A+B = C+D → 0 ≤ w →
      (f C + f D)*w ≤ (f A + f B)*w := by
  sorry

end OMA.S_arxiv_2608_15671