import Mathlib

/-!
# Square-zero inputs to a parallel sum

Source: https://arxiv.org/abs/2611.33877, Proposition 2.3, by Yaashaa Golovanov.

In a unital ring, subtracting a term with square-zero outer factors
preserves square-zero. For a parallel sum, one square-zero input
therefore gives a square-zero result, and two give zero.
-/

namespace OMA.S_arxiv_2611_33877

/-- The parallel sum with an explicit inverse for the sum of the inputs. -/
def parallelSum {R : Type} [Ring R] (N C B : R) : R := N * B * C

theorem main :
    ∀ (R : Type) [Ring R],
      (∀ N G : R, N ^ 2 = 0 → (N - N * G * N) ^ 2 = 0) ∧
      (∀ N C B : R, B * (N + C) = 1 → (N + C) * B = 1 →
        ((N ^ 2 = 0 ∨ C ^ 2 = 0) → parallelSum N C B ^ 2 = 0) ∧
        (N ^ 2 = 0 → C ^ 2 = 0 → parallelSum N C B = 0)) := by
  sorry

end OMA.S_arxiv_2611_33877