import Mathlib

/-!
# Cancellation in multiplicative racks

Source: https://arxiv.org/abs/2611.34851, Proposition 4.4, by Akihiro Takano.

Left and right cancellation are equivalent for the underlying monoid
of a multiplicative rack. Under either cancellation law, the rack
operation is idempotent and hence is a quandle operation.
-/

namespace OMA.S_arxiv_2611_34851

structure MultiplicativeRack (M : Type) [Monoid M] where
  act : M → M → M
  bijective : ∀ y, Function.Bijective (fun x => act x y)
  distributive : ∀ x y z, act (act x y) z = act (act x z) (act y z)
  move : ∀ x y, x * y = y * act x y
  act_mul : ∀ x y z, act x (y * z) = act (act x y) z
  mul_act : ∀ x y z, act (x * y) z = act x z * act y z

def LeftCancels (M : Type) [Monoid M] : Prop :=
  ∀ a x y : M, a * x = a * y → x = y

def RightCancels (M : Type) [Monoid M] : Prop :=
  ∀ a x y : M, x * a = y * a → x = y

theorem main :
    ∀ (M : Type) [Monoid M] (r : MultiplicativeRack M),
      (LeftCancels M ↔ RightCancels M) ∧
      (LeftCancels M ∨ RightCancels M → ∀ x, r.act x x = x) := by
  sorry

end OMA.S_arxiv_2611_34851