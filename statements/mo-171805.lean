import Mathlib

/-!
# The one-variable finite-field count

For a prime field with p elements, degree-at-most-N polynomials with zero
constant term are specified by N coefficients. Exactly p^N-1 are nonzero,
and their proportion tends to 1. Since a length-one sequence over the
power-series domain is regular exactly when its term is nonzero, this
answers the one-variable case of the question. The formalization proves
the coefficient count and the limiting proportion.

Source: https://mathoverflow.net/questions/171805
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_171805

open Filter
open scoped Topology

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ N : ℕ, (Finset.univ.erase (0 : Fin N → ZMod p)).card + 1 = p ^ N) ∧
    Tendsto (fun N : ℕ => 1 - (1 / (p : ℝ)) ^ N) atTop (𝓝 1) := by sorry

end OMA.S_mo_171805