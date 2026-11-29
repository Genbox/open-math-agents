import Mathlib

/-!
# Restricting the isomorphism-class poset of subgroups

Source: https://arxiv.org/abs/2611.34180, Lemma 2.1.
Authors: Tushar Halder and Sachin Ballal.

The subgroup isomorphism classes of a finite group are ordered by embeddability.
If a poset isomorphism between the subgroup classes of two finite groups sends
the class of L to the class of M, then the subgroup-class posets of L and M
are themselves isomorphic. We use a relation isomorphism for this order.
-/

namespace OMA.S_arxiv_2611_34180

def subgroupSetoid (G : Type) [Group G] : Setoid (Subgroup G) where
  r A B := Nonempty (A ≃* B)
  iseqv := ⟨fun _ => ⟨MulEquiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev SubgroupType (G : Type) [Group G] := Quotient (subgroupSetoid G)

def classOf {G : Type} [Group G] (A : Subgroup G) : SubgroupType G :=
  Quotient.mk _ A

def Embeds (A B : Type) [Group A] [Group B] : Prop :=
  ∃ f : A →* B, Function.Injective f

theorem embedsCongr {A B C D : Type} [Group A] [Group B] [Group C] [Group D]
    (e : A ≃* B) (f : C ≃* D) : Embeds A C ↔ Embeds B D := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨f.toMonoidHom.comp (g.comp e.symm.toMonoidHom),
      f.injective.comp (hg.comp e.symm.injective)⟩
  · rintro ⟨g, hg⟩
    exact ⟨f.symm.toMonoidHom.comp (g.comp e.toMonoidHom),
      f.symm.injective.comp (hg.comp e.injective)⟩

def embeddable {G : Type} [Group G] (x y : SubgroupType G) : Prop :=
  Quotient.liftOn₂ x y (fun A B => Embeds A B)
    (fun _ _ _ _ ⟨e⟩ ⟨f⟩ => propext (embedsCongr e f))

theorem main :
    ∀ {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
      (L : Subgroup G) (M : Subgroup H)
      (φ : embeddable (G := G) ≃r embeddable (G := H)),
    φ (classOf L) = classOf M →
    Nonempty (embeddable (G := L) ≃r embeddable (G := M)) := by
  sorry

end OMA.S_arxiv_2611_34180