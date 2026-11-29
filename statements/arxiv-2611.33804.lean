import Mathlib

/-!
# Counting bounds for star rectangle covers

Source: https://arxiv.org/abs/2611.33804, Lemma 3.3.
Authors: M. Perez and J. Flores.

For a finite nonempty family of nonempty facets, write `τ` for the minimum
transversal size and `ρ` for the minimum number of pairs of vertices
covering all ordered pairs of facets. If `F` counts the facets and `δ`
is the maximum number containing one vertex, then ⌈τF/δ⌉ ≤ ρ ≤ τ².
The facet family is indexed by a finite type.
-/

namespace OMA.S_arxiv_2611_33804

def IsTransversal {V ι : Type} (facet : ι → Finset V) (S : Finset V) : Prop :=
  ∀ i, ∃ v ∈ S, v ∈ facet i

def IsRectangleCover {V ι : Type} (facet : ι → Finset V)
    (R : Finset (V × V)) : Prop :=
  ∀ i j, ∃ p ∈ R, p.1 ∈ facet i ∧ p.2 ∈ facet j

def starSize {V ι : Type} [Fintype ι] [DecidableEq V]
    (facet : ι → Finset V) (v : V) : ℕ :=
  (Finset.univ.filter fun i => v ∈ facet i).card

theorem main :
    ∀ {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [Nonempty ι]
      (facet : ι → Finset V), (∀ i, (facet i).Nonempty) →
    ∀ (S : Finset V) (R : Finset (V × V)),
      IsTransversal facet S →
      (∀ T, IsTransversal facet T → S.card ≤ T.card) →
      IsRectangleCover facet R →
      (∀ Q, IsRectangleCover facet Q → R.card ≤ Q.card) →
      let δ := Finset.univ.sup (starSize facet)
      (S.card * Fintype.card ι + δ - 1) / δ ≤ R.card ∧ R.card ≤ S.card ^ 2 := by
  sorry

end OMA.S_arxiv_2611_33804