import Mathlib

/-!
# A centered error bound for even convex functions

Source: https://arxiv.org/abs/2611.36720, equation (30).
Authors: Pantelis Sopasakis and Eleftherios E. Vlahakis.

For two even convex real functions, bounds on their centered values
give a bound for the difference with the maximum of the two constants.
This states the one-dimensional case of the centered error estimate.
-/

namespace OMA.S_arxiv_2611_36720

theorem main : ∀ (f g : ℝ → ℝ) (L M : ℝ),
    ConvexOn ℝ Set.univ f → ConvexOn ℝ Set.univ g →
    (∀ x, f (-x) = f x) → (∀ x, g (-x) = g x) →
    (∀ x, |f x - f 0| ≤ L * |x|) →
    (∀ x, |g x - g 0| ≤ M * |x|) →
    ∀ x, |(f x - f 0) - (g x - g 0)| ≤ max L M * |x| := by
  sorry

end OMA.S_arxiv_2611_36720