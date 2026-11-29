import Mathlib

/-!
# Lipschitz continuity of a spectral-radius envelope

Source: https://arxiv.org/abs/2611.26462, Lemma 2.1(i).
Authors: Zakariae Aznay and Fadil Chabbabi.

The envelope takes the supremum of the spectral radii of right products
with elements of the closed unit ball. This statement covers the
Lipschitz estimate in part (i).
-/

namespace OMA.S_arxiv_2611_26462

def spectralNorms {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (y : A) : Set ℝ :=
  {r | ∃ c : A, ‖c‖ ≤ 1 ∧ ∃ z ∈ spectrum ℂ (y * c), r = ‖z‖}

noncomputable def envelope {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (y : A) : ℝ :=
  sSup (spectralNorms y)

theorem main : ∀ (A : Type) [NormedRing A] [NormOneClass A] [Nontrivial A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (y h : A),
    |envelope (y + h) - envelope y| ≤ ‖h‖ := by
  sorry

end OMA.S_arxiv_2611_26462