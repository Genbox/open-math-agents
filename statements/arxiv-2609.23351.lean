import Mathlib

/-!
# Associativity inclusion for coproducts of ideals
Proposition 6 of “The Coproduct of Ideals and the Coprime Spectrum”:
[[I:J]:K] is contained in [I:[J:K]], where [I:J] = (J : ann(I)).
We prove the same inclusion for arbitrary subsets of a commutative ring.
Source: https://arxiv.org/abs/2609.23351, Proposition 6
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2609_23351

def ann {R : Type*} [CommRing R] (I : Set R) : Set R :=
  {a | ∀ i ∈ I, a * i = 0}

def coproduct {R : Type*} [CommRing R] (I J : Set R) : Set R :=
  {x | ∀ a ∈ ann I, x * a ∈ J}

theorem main : ∀ (R : Type*) [CommRing R] (I J K : Set R),
    coproduct (coproduct I J) K ⊆ coproduct I (coproduct J K) := by sorry

end OMA.S_arxiv_2609_23351