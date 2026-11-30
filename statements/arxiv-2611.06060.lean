import Mathlib

/-!
# Wilker-type properties: testing the inner weak Wilker property on subspaces

Source: https://arxiv.org/abs/2611.06060, Proposition 3.3
(W. Wang, J. Tang, "On Wilker-Type Properties", 2026)
Credit: @Genbox

For a space `X`, a compact `K ⊆ X` and open `U₁ U₂ ⊆ X` with `K ⊆ U₁ ∪ U₂`, the *weak Wilker
property* `Ww` asks for Lindelöf sets `L₁ ⊆ U₁`, `L₂ ⊆ U₂` of `X` with `K ⊆ L₁ ∪ L₂`; the *inner
weak Wilker property* `Wi` additionally asks `L₁, L₂ ⊆ K`.

Proposition 3.3 of the paper: for a space `X` the following are equivalent:
(1) `X ∈ Wi`; (2) every subspace `B ⊆ X` is in `Wi`; (3) every subspace `B ⊆ X` is in `Ww`;
(4) every compact subspace `K ⊆ X` is in `Ww`.
`main` states the three equivalences (1) ↔ (2), (1) ↔ (3), (1) ↔ (4). Subspaces are
`↥B` with the induced topology.

Honest remark on the formalization: the paper says the witnesses range over the families of
nonempty compact/Lindelöf sets; taken literally this would fail already for `U₂ = ∅`, so (as
the intended reading requires) the witnesses are allowed to be empty, i.e. `IsLindelof` in
Mathlib's sense is used without a nonemptiness side condition. Compact sets `K` are not
required to be nonempty either (the empty case is trivial).
-/

namespace OMA.S_arxiv_2611_06060

/-- Weak Wilker property `Ww`: a compact set inside `U₁ ∪ U₂` is covered by Lindelöf sets
`L₁ ⊆ U₁`, `L₂ ⊆ U₂`. -/
def Ww (X : Type) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ U₁ U₂ : Set X, IsOpen U₁ → IsOpen U₂ → K ⊆ U₁ ∪ U₂ →
    ∃ L₁ L₂ : Set X, IsLindelof L₁ ∧ IsLindelof L₂ ∧ L₁ ⊆ U₁ ∧ L₂ ⊆ U₂ ∧ K ⊆ L₁ ∪ L₂

/-- Inner weak Wilker property `Wi`: as `Ww`, with the Lindelöf witnesses inside `K`. -/
def Wi (X : Type) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ U₁ U₂ : Set X, IsOpen U₁ → IsOpen U₂ → K ⊆ U₁ ∪ U₂ →
    ∃ L₁ L₂ : Set X, IsLindelof L₁ ∧ IsLindelof L₂ ∧ L₁ ⊆ K ∩ U₁ ∧ L₂ ⊆ K ∩ U₂ ∧
      K ⊆ L₁ ∪ L₂

/-- Proposition 3.3 of arXiv:2611.06060: `Wi` is equivalent to `Wi` (resp. `Ww`) of all
subspaces, and to `Ww` of all compact subspaces. -/
theorem main : ∀ (X : Type) [TopologicalSpace X],
    (Wi X ↔ ∀ B : Set X, Wi B) ∧ (Wi X ↔ ∀ B : Set X, Ww B) ∧
    (Wi X ↔ ∀ K : Set X, IsCompact K → Ww K) := by
  sorry

end OMA.S_arxiv_2611_06060
