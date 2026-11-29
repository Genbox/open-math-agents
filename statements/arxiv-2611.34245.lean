import Mathlib

/-!
# Characterizations of the square order

Source: https://arxiv.org/abs/2611.34245, Proposition 2.5, by Dragan S. Rakić.

The space preorder is expressed by the equivalent two matrix
factorizations. For group-invertible matrices, the proposition gives
projector and inverse characterizations of the square order.
-/

namespace OMA.S_arxiv_2611_34245

def IsGroupInverse {R : Type} [Monoid R] (a x : R) : Prop :=
  a * x * a = a ∧ x * a * x = x ∧ a * x = x * a

def SpaceLE {R : Type} [Monoid R] (a b : R) : Prop :=
  ∃ x y, a = b * x ∧ a = y * b

def SquareLE {R : Type} [Monoid R] (a b : R) : Prop :=
  SpaceLE a b ∧ a ^ 3 = a * b * a

theorem main :
    ∀ (n : ℕ) (A B X Y : Matrix (Fin n) (Fin n) ℂ),
      IsGroupInverse A X → IsGroupInverse B Y →
      let Q := A * X
      let P := B * Y
      ((Q * P = Q ∧ P * Q = Q) ↔ SpaceLE A B) ∧
      (SpaceLE A B ↔ A = P * A * P) ∧
      (SquareLE A B ↔ SpaceLE A B ∧ A = Q * B * Q) ∧
      (SquareLE A B ↔ SpaceLE A B ∧ ∃ E : Matrix (Fin n) (Fin n) ℂ, E * E = E ∧ A = E * B * E) ∧
      (SquareLE A B ↔ SpaceLE A B ∧ X = X * B * X) := by
  sorry

end OMA.S_arxiv_2611_34245