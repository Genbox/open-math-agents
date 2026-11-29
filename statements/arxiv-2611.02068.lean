import Mathlib

/-!
# Local minima of homogeneous quadratic functions
Hugo Aduén, The local-to-global minimum problem of Calvert and Vamanamurthy:
a quartic counterexample in three variables and the cubic case in all dimensions,
Proposition 5.2. This is the translated and normalized quadratic-form case:
a local minimum at zero is global. The homogeneity hypothesis generalizes
quadratic forms; the statement does not formalize the polynomial translation.

Source: https://arxiv.org/abs/2611.02068, Proposition 5.2
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_02068

theorem main : ∀ (n : ℕ) (Q : (Fin n → ℝ) → ℝ),
    (∀ (t : ℝ) (x : Fin n → ℝ), Q (t • x) = t^2 * Q x) →
    IsLocalMin Q 0 → ∀ x, Q 0 ≤ Q x := by sorry

end OMA.S_arxiv_2611_02068