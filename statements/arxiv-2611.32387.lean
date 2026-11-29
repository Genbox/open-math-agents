import Mathlib

/-!
# Pairing invariants of the reduced similarity action

Source: https://arxiv.org/abs/2611.32387, Lemma 5.5, by Himadri Mukherjee,
Gunja Sachdeva, and Adeep Varghese.

The off-diagonal row and column over the residue field are represented
by a linear functional and a vector. Under the reduced action equations
their pairing and their individual vanishing are invariant.
-/

namespace OMA.S_arxiv_2611_32387

abbrev Column (K : Type) := Fin 2 → K
abbrev Row (K : Type) [Field K] := Column K →ₗ[K] K

def Related {K : Type} [Field K] (A : Column K ≃ₗ[K] Column K) (e : Kˣ)
    (u u' : Row K) (v v' : Column K) : Prop :=
  A v = (e : K) • v' ∧ ∀ x, (e : K) * u x = u' (A x)

theorem main :
    ∀ (K : Type) [Field K] (A : Column K ≃ₗ[K] Column K) (e : Kˣ)
      (u u' : Row K) (v v' : Column K), Related A e u u' v v' →
      u v = u' v' ∧ (u = 0 ↔ u' = 0) ∧ (v = 0 ↔ v' = 0) := by
  sorry

end OMA.S_arxiv_2611_32387