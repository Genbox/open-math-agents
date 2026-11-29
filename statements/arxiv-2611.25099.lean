import Mathlib

/-!
# Flatness from the number of elements of a type

Source: https://arxiv.org/abs/2611.25099, Corollary 3.5, by Gabe Cunningham,
Claudio Alexandre Piedade and Philippe Tranchida.

The incidence data retain chambers, their flags with two types omitted,
and the common number of elements of a prescribed type in the corresponding
rank-two residues.
-/

namespace OMA.S_arxiv_2611_25099

structure Incidence (I X : Type) where
  kind : X → I
  incident : X → X → Prop
  symmetric : Symmetric incident
  relSameKind : ∀ {x y}, kind x = kind y → incident x y → x = y

def IsChamber {I X : Type} (G : Incidence I X) (C : I → X) : Prop :=
  (∀ i, G.kind (C i) = i) ∧ ∀ i j, i ≠ j → G.incident (C i) (C j)

noncomputable def elements {I X : Type} [Fintype X] (G : Incidence I X) (i : I) :
    Finset X := by
  classical
  exact Finset.univ.filter (fun x => G.kind x = i)

noncomputable def residueElements {I X : Type} [Fintype X] (G : Incidence I X)
    (C : I → X) (i j : I) : Finset X := by
  classical
  exact (elements G i).filter (fun x => ∀ k, k ≠ i → k ≠ j → G.incident x (C k))

def Flat {I X : Type} (G : Incidence I X) (i k : I) : Prop :=
  ∀ x y, G.kind x = i → G.kind y = k → G.incident x y

theorem main : ∀ (I X : Type) [Fintype X] (G : Incidence I X) (i j : I) (p : ℕ),
    i ≠ j →
    (∃ C : I → X, IsChamber G C) →
    (∀ y : X, ∃ C : I → X, IsChamber G C ∧ C (G.kind y) = y) →
    (∀ C : I → X, IsChamber G C → (residueElements G C i j).card = p) →
    ((elements G i).card = p ↔ ∀ k, k ≠ i → k ≠ j → Flat G i k) := by
  sorry

end OMA.S_arxiv_2611_25099