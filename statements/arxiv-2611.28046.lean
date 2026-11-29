import Mathlib

/-!
# Equivalent orbit-minimization criteria for an invariant divergence

Source: https://arxiv.org/abs/2611.28046, Proposition 3.2.
Author: Rongbiao Thomas Wang.

The invariant domain is the type on which the group acts. The chosen
representative of each orbit plays the role of its point in the closed
Weyl chamber. The equivalence uses only the orbit-representative
properties and simultaneous invariance of the divergence.
-/

namespace OMA.S_arxiv_2611_28046

structure OrbitRepresentative (K X : Type) [Group K] [MulAction K X] where
  chamber : Set X
  rep : X → X
  mem_chamber : ∀ x, rep x ∈ chamber
  attainable : ∀ x, ∃ u : K, u • x = rep x
  invariant : ∀ (u : K) (x : X), rep (u • x) = rep x
  fixed : ∀ x ∈ chamber, rep x = x

def Contractive {K X : Type} [Group K] [MulAction K X]
    (C : OrbitRepresentative K X) (D : X → X → ℝ) : Prop :=
  ∀ a b, D (C.rep a) (C.rep b) ≤ D a b

def LeftMinimum {K X : Type} [Group K] [MulAction K X]
    (C : OrbitRepresentative K X) (D : X → X → ℝ) : Prop :=
  ∀ a y, y ∈ C.chamber →
    IsLeast (Set.range (fun u : K => D (u • a) y)) (D (C.rep a) y)

def RightMinimum {K X : Type} [Group K] [MulAction K X]
    (C : OrbitRepresentative K X) (D : X → X → ℝ) : Prop :=
  ∀ a y, y ∈ C.chamber →
    IsLeast (Set.range (fun u : K => D y (u • a))) (D y (C.rep a))

theorem main : ∀ (K X : Type) [Group K] [MulAction K X]
    (C : OrbitRepresentative K X) (D : X → X → ℝ),
    (∀ (u : K) a b, D (u • a) (u • b) = D a b) →
    (Contractive C D ↔ LeftMinimum C D) ∧ (Contractive C D ↔ RightMinimum C D) := by
  sorry

end OMA.S_arxiv_2611_28046