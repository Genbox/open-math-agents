import Mathlib

/-!
# Element orders in the additive group of a unital right near-ring

Source: https://arxiv.org/abs/2611.33910, Lemma 2.6.
Author: Loïc Foissy.

The underlying group law is written multiplicatively. If the unit for
the second product has finite order, every group element has finite
order dividing that order.
-/

namespace OMA.S_arxiv_2611_33910

structure RightNearRing (G : Type) [Group G] where
  product : G → G → G
  unit : G
  product_assoc : ∀ x y z, product (product x y) z = product x (product y z)
  unit_product : ∀ x, product unit x = x
  product_unit : ∀ x, product x unit = x
  right_distrib : ∀ x y z, product (x * y) z = product x z * product y z

theorem main : ∀ (G : Type) [Group G] (N : RightNearRing G),
    IsOfFinOrder N.unit → ∀ x : G, IsOfFinOrder x ∧ orderOf x ∣ orderOf N.unit := by
  sorry

end OMA.S_arxiv_2611_33910