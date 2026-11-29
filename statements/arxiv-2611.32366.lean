import Mathlib

/-!
# The normalizer of a left regular representation

Source: https://arxiv.org/abs/2611.32366, Lemma 2.5 (Godsil–Royle).
Authors: Tingzeng Wu, Liang Qin, Yong Yu, and Xing Gao.

The normalizer consists of the permutations given by left translation
after a group automorphism.
-/

namespace OMA.S_arxiv_2611_32366

def leftTranslation (G : Type) [Group G] : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' x y := by ext z; exact mul_assoc x y z

def leftRegular (G : Type) [Group G] : Subgroup (Equiv.Perm G) :=
  (leftTranslation G).range

theorem main : ∀ (G : Type) [Group G] (p : Equiv.Perm G),
    p ∈ Subgroup.normalizer (leftRegular G : Set (Equiv.Perm G)) ↔
      ∃ g : G, ∃ θ : G ≃* G, ∀ x : G, p x = g * θ x := by
  sorry

end OMA.S_arxiv_2611_32366