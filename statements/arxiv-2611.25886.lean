import Mathlib

/-!
# Rescaling rational factors of an integer polynomial

Source: https://arxiv.org/abs/2611.25886, Lemma 2.0.1 (Gauss).
Authors: Dietrich Burde and Wolfgang Alexander Moens.

A factorization of an integer polynomial over the rationals can be rescaled
by reciprocal nonzero constants so that both factors have integer coefficients.
-/

namespace OMA.S_arxiv_2611_25886

open Polynomial

theorem main : ∀ (f : ℤ[X]) (g h : ℚ[X]),
    f.map (algebraMap ℤ ℚ) = g * h →
    ∃ a : ℚ, a ≠ 0 ∧ ∃ u v : ℤ[X],
      u.map (algebraMap ℤ ℚ) = C a * g ∧
      v.map (algebraMap ℤ ℚ) = C a⁻¹ * h ∧ f = u * v := by
  sorry

end OMA.S_arxiv_2611_25886