import Mathlib

open scoped PowerSeries.WithPiTopology

/-!
# Congruence for Euler products

Source: https://arxiv.org/abs/2611.26943, Lemma 2.1, by Li Zhang.

The coefficientwise congruence is expressed as equality of formal
power series after reduction to the residue ring modulo the stated power of three.
-/

namespace OMA.S_arxiv_2611_26943

noncomputable def eulerFactor (R : Type) [CommRing R] (k i : ℕ) : PowerSeries R :=
  1 - PowerSeries.X ^ (k * (i + 1))

noncomputable def etaProduct (R : Type) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    PowerSeries R :=
  ∏' i, eulerFactor R k i

theorem main : ∀ (k r : ℕ), 0 < k →
    PowerSeries.map (Int.castRingHom (ZMod (3 ^ (r + 1))))
      (etaProduct ℤ k ^ (3 ^ (r + 1))) =
    PowerSeries.map (Int.castRingHom (ZMod (3 ^ (r + 1))))
      (etaProduct ℤ (3 * k) ^ (3 ^ r)) := by
  sorry

end OMA.S_arxiv_2611_26943