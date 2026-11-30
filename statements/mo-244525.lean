import Mathlib

/-!
# Deterministic bounds for the weighted Bernoulli sum
In MathOverflow question 244525, admissible weights are nonnegative, sum
 to one, and are each at most c/n. For any fixed set of indices at which the
Bernoulli variables equal one, we bound the weighted sum above and below in
terms of the number of successes and failures. This is a deterministic
ingredient; the probability and its optimal concentration bound are not
formalized.

Source: https://mathoverflow.net/questions/244525
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_244525

theorem main (n : ℕ) (a : Fin n → ℝ) (cap : ℝ) (s : Finset (Fin n))
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, a i ≤ cap)
    (hsum : ∑ i, a i = 1) :
    (∑ i ∈ s, a i) ≤ cap * s.card ∧
    1 - cap * (n - s.card) ≤ ∑ i ∈ s, a i := by sorry

end OMA.S_mo_244525