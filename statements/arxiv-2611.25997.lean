import Mathlib

/-!
# Closed subsets of a lattice
Takayuki Hibi and Francesco Navarra, Proposition 2.4(b,c): closed subsets
are closed under meet and join, every nonempty interval is closed, and a
nonempty intersection of closed subsets is closed. The definition uses the
intrinsic criterion in Proposition 2.4(a). These assertions hold in arbitrary
lattices, without finiteness or modularity assumptions.

Source: https://arxiv.org/abs/2611.25997, Proposition 2.4(b,c)
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_25997

def Closed {L : Type*} [Lattice L] (W : Set L) : Prop := W.Nonempty ∧
  ∀ a b, ¬a≤b → ¬b≤a → (a∈W ∧ b∈W ↔ a⊓b∈W ∧ a⊔b∈W)

theorem main : ∀ (L : Type*) [Lattice L],
    (∀ W : Set L, Closed W → ∀ a b, a∈W → b∈W → a⊓b∈W ∧ a⊔b∈W) ∧
    (∀ l u : L, l≤u → Closed (Set.Icc l u)) ∧
    (∀ F : Set (Set L), (∀ W∈F, Closed W) → (⋂₀ F).Nonempty → Closed (⋂₀ F)) := by sorry

end OMA.S_arxiv_2611_25997