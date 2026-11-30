import Mathlib

namespace OMA.S_mo_409634

/-- https://mathoverflow.net/questions/409634
For a single reducible generator a*b, its principal ideal has radical equal
to the intersection of the radicals of the two principal factor ideals.
This works in any commutative ring and can be iterated for products of
linear polynomials; it does not purport to solve arbitrary sums of such
principal ideals. -/
theorem main : ∀ (R : Type) [CommRing R] (a b : R),
    (Ideal.span ({a*b} : Set R)).radical =
      (Ideal.span ({a} : Set R)).radical ⊓ (Ideal.span ({b} : Set R)).radical := by
  sorry

end OMA.S_mo_409634
