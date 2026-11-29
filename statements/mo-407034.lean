import Mathlib

namespace OMA.S_mo_407034

/-- https://mathoverflow.net/questions/407034
A sufficient condition is absolute summability of the coefficients:
in any real Banach space, an absolutely summable scalar sequence times
uniformly bounded vectors is summable over the integers. Applied to
L²-translates, all vector norms equal the norm of the original function.
Summability over integers is unconditional; this does not claim that ℓ²
coefficients suffice. -/
theorem main (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℤ → ℝ) (v : ℤ → E) (M : ℝ) (ha : Summable (fun i => ‖a i‖))
    (hv : ∀ i, ‖v i‖ ≤ M) : Summable (fun i => a i • v i) := by
  sorry

end OMA.S_mo_407034