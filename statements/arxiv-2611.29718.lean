import Mathlib

/-!
# Differences of powers of two

Source: https://arxiv.org/abs/2611.29718, Lemma 1.
Roman Bacik proves that nonzero differences of two powers of two uniquely
identify the ordered pair of exponents. The powers and differences are
represented in the rational numbers, with natural-number exponents.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_29718

theorem main : ∀ i j k l : ℕ, i ≠ j → k ≠ l →
    (2 : ℚ) ^ i - 2 ^ j = 2 ^ k - 2 ^ l → i = k ∧ j = l := by
  sorry

end OMA.S_arxiv_2611_29718