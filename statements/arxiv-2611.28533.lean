import Mathlib

open Polynomial

/-!
# Vanishing polynomial derivatives in positive characteristic

Source: https://arxiv.org/abs/2611.28533, Lemma 4.2,
Albert Cochrane, Todd Cochrane, and Craig Spencer.

This is the polynomial case of Lemma 4.2. Over a perfect field of
characteristic p, a polynomial with zero derivative is both a polynomial
in X to the p-th power and a p-th power of a polynomial. Over the prime
field the two representations use the same polynomial.
-/

namespace OMA.S_arxiv_2611_28533

theorem main :
    (∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
      (f : K[X]), f.derivative = 0 →
      (∃ F : K[X], f = F.comp (X ^ p)) ∧ (∃ G : K[X], f = G ^ p)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : (ZMod p)[X]), f.derivative = 0 →
      ∃ F : (ZMod p)[X], f = F.comp (X ^ p) ∧ F.comp (X ^ p) = F ^ p) := by
  sorry

end OMA.S_arxiv_2611_28533