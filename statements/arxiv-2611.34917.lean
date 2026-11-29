import Mathlib

/-!
# Swapping the moduli in a sum of inverse fractions

Source: https://arxiv.org/abs/2611.34917, Lemma 2.1, Alexandru Pascadi.

The inverse modulo a positive modulus is represented by a Bézout
coefficient. Congruence modulo one of rational numbers means that
their difference is an integer.
-/

namespace OMA.S_arxiv_2611_34917

def inverseRepresentative (x m : ℤ) : ℤ := x.gcdA m

theorem main : ∀ a b x y : ℤ, 0 < a → 0 < b → IsCoprime a b → IsCoprime x (a*b) →
    ∃ k : ℤ, (inverseRepresentative (a*x) b : ℚ) * y / b +
      (inverseRepresentative (b*x) a : ℚ) * y / a =
      (inverseRepresentative x (a*b) : ℚ) * y / ((a : ℚ)*b) + k := by
  sorry

end OMA.S_arxiv_2611_34917