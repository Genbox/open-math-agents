import Mathlib

/-!
# A redundant strip with a nonzero center
Source: https://arxiv.org/abs/2611.23812, Remark 6.3
Author: Youjiang Lin
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the geometric example in Remark 6.3: throughout the
specified motion, the third strip is redundant on the square. Consequently
the feasible set does not depend on the parameter.
-/

namespace OMA.S_arxiv_2611_23812

def region (t : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |p.1 + p.2 - (1 - t)| ≤ 10}

theorem main :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      region t = {p | |p.1| ≤ 1 ∧ |p.2| ≤ 1} := by
  sorry

end OMA.S_arxiv_2611_23812