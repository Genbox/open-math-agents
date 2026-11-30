import Mathlib

open scoped InnerProductSpace

/-!
# Equality in a unit-vector sharing constraint

Source: https://arxiv.org/abs/2611.13858, Proposition 2.
Authors: Liqun Qi and Gaohang Yu.

Two real inner-product vectors with squared norms one and inner product
one are equal. This is the multiplicity-one sharing conclusion, stated
independently of the surrounding coefficient identities.
-/

namespace OMA.S_arxiv_2611_13858

theorem main : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) (hu : ⟪u, u⟫_ℝ = 1) (hv : ⟪v, v⟫_ℝ = 1)
    (huv : ⟪u, v⟫_ℝ = 1), u = v := by
  sorry

end OMA.S_arxiv_2611_13858