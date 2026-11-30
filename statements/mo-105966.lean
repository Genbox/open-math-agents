import Mathlib

namespace OMA.S_mo_105966

/-- For the rational bivariate series `1/(1-X-Y)`, the diagonal coefficients
are the central binomial numbers. After reduction modulo `2`, that diagonal
is the constant series `1`, hence algebraic. The coefficient formula is
used here as the definition of the series; the general almost-all-primes
question of MathOverflow 105966 is not addressed.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    PowerSeries.mk (fun n : ℕ => (Nat.centralBinom n : ZMod 2)) = (1 : PowerSeries (ZMod 2)) := by
  sorry

end OMA.S_mo_105966