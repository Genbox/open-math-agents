import Mathlib

/-!
# Squaring on one plus the Jacobson radical

Source: https://arxiv.org/abs/2611.28672, Lemma 2.2.
Authors: Priya Dhankhar and Sanjay Kumar Singh.

In a finite commutative ring with identity and odd characteristic, squaring
is a bijection on the elements congruent to 1 modulo the Jacobson radical.
-/

namespace OMA.S_arxiv_2611_28672

abbrev OnePlusRadical (R : Type) [CommRing R] :=
  {u : R // u - 1 ∈ Ideal.jacobson (⊥ : Ideal R)}

def squareRadical (R : Type) [CommRing R] (u : OnePlusRadical R) : OnePlusRadical R :=
  ⟨u.val ^ 2, by
    rw [show u.val ^ 2 - 1 = (u.val + 1) * (u.val - 1) by ring]
    exact (Ideal.jacobson (⊥ : Ideal R)).mul_mem_left _ u.property⟩

theorem main :
    ∀ {R : Type} [CommRing R] [Finite R], Odd (ringChar R) →
      Function.Bijective (squareRadical R) := by
  sorry

end OMA.S_arxiv_2611_28672