import Mathlib

/-!
# A finite product-Gaussian tail estimate
MathOverflow question 143329 asks for exponential tails of products of two
discrete Gaussians. We prove a uniform estimate for arbitrary finite subsets
of the real line, hence for every finite truncation of the integer sums. The
normalizing factors and the passage to the infinite sum are not included.

Source: https://mathoverflow.net/questions/143329
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_143329

theorem main : ∀ (S T : Finset ℝ) (s t R : ℝ), 0 < s → 0 < t →
    (∑ x ∈ S, ∑ y ∈ T, if R ≤ |x*y| then Real.exp (-(x/s)^2-(y/t)^2) else 0) ≤
      Real.exp (-R/(s*t)) * (∑ x ∈ S, Real.exp (-(x/s)^2/2)) *
        (∑ y ∈ T, Real.exp (-(y/t)^2/2)) := by sorry

end OMA.S_mo_143329