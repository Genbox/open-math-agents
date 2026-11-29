import Mathlib

/-!
# Commutation identities for two elements in the family R(h)

Source: https://arxiv.org/abs/2611.34374, Lemma 8.5.
Authors: James Gómez and Helbert Venegas.

The identities are stated using the defining relations of the family,
so they hold in any algebra with elements satisfying those relations.
-/

namespace OMA.S_arxiv_2611_34374

def Relations {K R : Type} [Field K] [Ring R] [Algebra K R]
    (h : K) (x₁ x₂ y₁ y₂ : R) : Prop :=
  x₂ * x₁ = -(x₁ * x₂) ∧ y₂ * y₁ = -(y₁ * y₂) ∧
  y₁ * x₁ = h • (x₁ * y₁ + x₂ * y₁ + x₁ * y₂) ∧
  y₁ * x₂ = h • (x₁ * y₂) ∧
  y₂ * x₁ = h • (x₂ * y₁) ∧
  y₂ * x₂ = h • (-(x₂ * y₁) - x₁ * y₂ + x₂ * y₂)

def Z₁ {R : Type} [Ring R] (x₁ x₂ y₁ y₂ : R) : R :=
  x₁ * (y₁ + y₂) + x₂ * (y₁ - y₂)

def Z₂ {R : Type} [Ring R] (x₁ x₂ y₁ y₂ : R) : R :=
  x₁ * y₂ + x₂ * y₁

theorem main : ∀ (K R : Type) [Field K] [Ring R] [Algebra K R]
    (h : K) (x₁ x₂ y₁ y₂ : R), Relations h x₁ x₂ y₁ y₂ →
    let z₁ := Z₁ x₁ x₂ y₁ y₂
    let z₂ := Z₂ x₁ x₂ y₁ y₂
    z₁ * x₁ = h • (x₁ * z₁) ∧ z₁ * x₂ = h • (x₂ * z₁) ∧
    z₂ * x₁ = h • (x₂ * z₂) ∧ z₂ * x₂ = h • (-(x₁ * z₂)) ∧
    z₂ * z₁ = z₁ * z₂ := by
  sorry

end OMA.S_arxiv_2611_34374