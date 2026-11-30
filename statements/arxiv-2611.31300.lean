import Mathlib

/-!
# Parity of a binomial random variable
Source: https://arxiv.org/abs/2611.31300, Section 3, parity identity
Author: Xiaoyu Liu
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The binomial even-parity probability and its lower bound used in Section 3
are formalized. The probability is defined by the Bernoulli-trial parity
recurrence, starting with probability one for zero trials.
-/

namespace OMA.S_arxiv_2611_31300

def evenProbability (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => evenProbability p n * (1-p) + (1-evenProbability p n)*p

theorem main :
  ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1/2 →
    evenProbability p n = (1 + (1-2*p)^n)/2 ∧
    1/2 ≤ evenProbability p n := by
  sorry

end OMA.S_arxiv_2611_31300