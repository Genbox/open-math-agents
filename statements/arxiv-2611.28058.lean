import Mathlib

/-!
# Closure criterion for the twisted triple product on the Leech lattice

Source: https://arxiv.org/abs/2611.28058, Proposition 5.3.
Author: Jens Köplinger.

The octonion lattice L is the ambient additive group with distributive
multiplication. The two sublattices encode the pair and total sums in
Wilson's construction. The criterion uses the inclusion of twice L
in the sublattice for pair sums and applies to each additive twist of L.
-/

namespace OMA.S_arxiv_2611_28058

structure Blocks (R : Type) where
  x : R
  y : R
  z : R

def Wilson {R : Type} [AddCommGroup R] (T S : AddSubgroup R) (u : Blocks R) : Prop :=
  u.x + u.y ∈ T ∧ u.x + u.z ∈ T ∧ u.y + u.z ∈ T ∧ u.x + u.y + u.z ∈ S

def twisted {R : Type} [NonUnitalNonAssocRing R] (g : R ≃+ R) (x y : R) : R :=
  g.symm (g x * g y)

def multiply {R : Type} [Add R] (μ : R → R → R) (u v : Blocks R) : Blocks R :=
  ⟨μ u.x v.x + μ u.z v.y + μ u.y v.z,
   μ u.y v.y + μ u.x v.z + μ u.z v.x,
   μ u.z v.z + μ u.y v.x + μ u.x v.y⟩

def ProductClosed {R : Type} [AddCommGroup R] (μ : R → R → R) (U : AddSubgroup R) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, μ a b ∈ U

def TripleClosed {R : Type} [AddCommGroup R] (μ : R → R → R) (T S : AddSubgroup R) : Prop :=
  ∀ u v, Wilson T S u → Wilson T S v → Wilson T S (multiply μ u v)

theorem main : ∀ (R : Type) [NonUnitalNonAssocRing R] (T S : AddSubgroup R) (g : R ≃+ R),
    (∀ r : R, 2 • r ∈ T) →
    (TripleClosed (twisted g) T S ↔ ProductClosed (twisted g) T ∧ ProductClosed (twisted g) S) ∧
    (TripleClosed (twisted g) T S ↔
      ProductClosed (· * ·) (T.map g.toAddMonoidHom) ∧
      ProductClosed (· * ·) (S.map g.toAddMonoidHom)) := by
  sorry

end OMA.S_arxiv_2611_28058