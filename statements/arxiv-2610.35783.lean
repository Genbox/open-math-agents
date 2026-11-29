import Mathlib

/-!
# A weighted Gauss–Lucas lemma
Wenle Shi, Weak Hurwitz stability of extended Turán expressions for
Stirling–Whitney–Riordan and Laguerre polynomials, Lemma 2.1 in version 1.
A zero of a positive weighted sum of reciprocal differences lies in the convex
hull of the points with positive weights.

Source: https://arxiv.org/abs/2610.35783v1, Lemma 2.1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_35783

theorem main : ∀ (n : ℕ) (r : Fin n → ℂ) (ρ : Fin n → ℝ) (z : ℂ),
    (∀ i, 0 ≤ ρ i) → 0 < ∑ i, ρ i → (∀ i, z ≠ r i) →
    (∑ i, (ρ i : ℂ) / (z-r i)) = 0 →
    z ∈ convexHull ℝ (r '' {i | 0 < ρ i}) := by sorry

end OMA.S_arxiv_2610_35783