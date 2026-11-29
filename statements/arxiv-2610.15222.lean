import Mathlib

/-!
# A Fast Greedy Algorithm with a 0.45-Approximation Guarantee for the Airplane Refueling Problem

Source: https://arxiv.org/abs/2610.15222, Lemma 1.
Authors: Oleg Lomachenko and Arnold Enikeev.

For two adjacent jobs after total processing time S, ordering a before b gives at least as much objective value as ordering b before a exactly when a's priority w/(p(S+p)) is at least b's. Processing times are positive and S is nonnegative.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_15222

noncomputable def priority (S p w : ℝ) : ℝ := w / (p * (S + p))

noncomputable def contribution (S pa wa pb wb : ℝ) : ℝ := wa / (S + pa) + wb / (S + pa + pb)

theorem main : ∀ S pa pb wa wb : ℝ, 0 ≤ S → 0 < pa → 0 < pb →
    (contribution S pb wb pa wa ≤ contribution S pa wa pb wb ↔
      priority S pb wb ≤ priority S pa wa) := by
  sorry

end OMA.S_arxiv_2610_15222