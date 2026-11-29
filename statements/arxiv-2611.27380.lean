import Mathlib

/-!
# Central cones of symmetric magic squares of order four

Source: https://arxiv.org/abs/2611.27380v1, Lemma 2.1.
Authors: Xinru Jiang and Yueming Zhong.

In the five free entries of a symmetric magic square, each sign sector of the
central cone has the same integral linear coordinates. The final three
coordinates lie in the cone described by `p, q ≥ 0` and `0 ≤ r ≤ p + q`.
Its two pieces have the free coordinates in equation (2.9). The identities
are stated over ordered commutative rings, so the same formulas apply to
the real cones and to their integer lattices.
-/

namespace OMA.S_arxiv_2611_27380

abbrev Coord (K : Type) := K × K × K × K × K
abbrev Triple (K : Type) := K × K × K

variable {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def signed (positive : Bool) (x : K) : K := if positive then x else -x

def keep (positive : Bool) (x : K) : K := if positive then x else 0

def sector (ε τ : Bool) (u : Coord K) : Prop :=
  let (b, c, d, f, g) := u
  let s := d + f
  let L := b + c - s
  let T := b + g - s
  let Z := b + c + g
  0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ f ∧ 0 ≤ g ∧
    0 ≤ f - L ∧ 0 ≤ f + L ∧ 0 ≤ d - T ∧ 0 ≤ d + T ∧ 0 ≤ 2 * s - Z ∧
    b ≤ s ∧ c ≤ s ∧ g ≤ s ∧ s ≤ Z ∧ 0 ≤ signed ε L ∧ 0 ≤ signed τ T

def common (v : Coord K) : Prop :=
  let (α, β, p, q, r) := v
  0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ r ≤ p + q

def forward (ε τ : Bool) (u : Coord K) : Coord K :=
  let (b, c, d, f, g) := u
  let L := b + c - (d + f)
  let T := b + g - (d + f)
  let α := signed ε L
  let β := signed τ T
  (α, β, f - α, d - β, b - keep ε L - keep τ T)

def backward (ε τ : Bool) (v : Coord K) : Coord K :=
  let (α, β, p, q, r) := v
  let d := q + β
  let f := p + α
  let s := d + f
  let b := r + keep ε α + keep τ β
  (b, s + signed ε α - b, d, f, s + signed τ β - b)

abbrev piece (upper : Bool) (u : Triple K) : Prop :=
  let (p, q, r) := u
  0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ r ≤ p + q ∧ (if upper then q ≤ r else r < q)

abbrev free (upper : Bool) (u : Triple K) : Prop :=
  let (x, y, z) := u
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ (if upper then True else 0 < y)

def freeCoords (upper : Bool) (u : Triple K) : Triple K :=
  let (p, q, r) := u
  if upper then (p + q - r, r - q, q) else (p, q - r, r)

theorem main :
    ∀ (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K],
      (∀ ε τ, ∃ e : Coord K ≃ₗ[K] Coord K,
        (∀ u, e u = forward ε τ u) ∧
        (∀ v, e.symm v = backward ε τ v) ∧
        ∀ u, sector ε τ u ↔ common (e u)) ∧
      (∀ upper, Set.BijOn (freeCoords (K := K) upper) (piece upper) (free upper)) := by
  sorry

end OMA.S_arxiv_2611_27380