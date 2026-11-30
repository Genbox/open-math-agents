import Mathlib

/-!
# DA-lattices and normality of the lattice of closed sets

Source: https://arxiv.org/abs/2611.35207, Proposition 3.1.6
(A. Rezaei Aliabad, N. Sabzali, A. Taherifar, "Some new classes of lattices related to normal
and co-normal lattices", 2026)
Credit: @Genbox

For a bounded lattice `L` and `a : L`, the annihilator ideal is `a^⊥ = {x | x ⊓ a = ⊥}`.
`L` is a *DA-lattice* if whenever `a ⊓ b = ⊥` there are `a₁ ∈ a^⊥` and `b₁ ∈ b^⊥` with
`a₁^⊥ ∩ b₁^⊥ = {⊥}`. `L` is *co-normal* if whenever `a ⊓ b = ⊥` there are `x y` with
`x ⊔ y = ⊤`, `x ⊓ a = ⊥` and `y ⊓ b = ⊥`.

Proposition 3.1.6 (all three items): for a T1 space `X`, the lattice `C(X)` of closed subsets
(`TopologicalSpace.Closeds X`, ordered by inclusion, with bottom `∅` and top `univ`) is a
DA-lattice if and only if `X` is a normal space, if and only if `C(X)` is co-normal.
The paper cites Cornish for the equivalence of items (2) and (3); here it is proved in full.
Every lattice-theoretic notion is defined from the lattice structure alone (no
distributivity is assumed, none is needed).
-/

namespace OMA.S_arxiv_2611_35207

/-- The annihilator ideal `a^⊥ = {x | x ⊓ a = ⊥}` of an element of a bounded lattice. -/
def ann {L : Type*} [Lattice L] [BoundedOrder L] (a : L) : Set L := {x | x ⊓ a = ⊥}

/-- DA-lattice: `a ⊓ b = ⊥` gives `a₁ ∈ a^⊥`, `b₁ ∈ b^⊥` with `a₁^⊥ ∩ b₁^⊥ = {⊥}`. -/
def IsDALattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∀ a b : L, a ⊓ b = ⊥ → ∃ a₁ ∈ ann a, ∃ b₁ ∈ ann b, ann a₁ ∩ ann b₁ = {⊥}

/-- Co-normal lattice (Cornish's condition): `a ⊓ b = ⊥` gives `x ⊔ y = ⊤` with
`x ⊓ a = ⊥` and `y ⊓ b = ⊥`. -/
def IsCoNormalLattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ∀ a b : L, a ⊓ b = ⊥ → ∃ x y : L, x ⊔ y = ⊤ ∧ x ⊓ a = ⊥ ∧ y ⊓ b = ⊥

/-- Proposition 3.1.6 of arXiv:2611.35207, items (1), (2), (3). -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T1Space X],
    (IsDALattice (TopologicalSpace.Closeds X) ↔ NormalSpace X) ∧
    (NormalSpace X ↔ IsCoNormalLattice (TopologicalSpace.Closeds X)) := by
  sorry

end OMA.S_arxiv_2611_35207
