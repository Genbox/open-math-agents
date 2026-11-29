import Mathlib

/-!
# Conjugating a generalized Cayley graph

Source: https://arxiv.org/abs/2611.28659, Proposition 2.1,
by Yingbi Jiang, Pengfei Guo, and Jin-Hua Xie.

Transporting the connection set by a group automorphism and conjugating
the involution by that same automorphism gives an isomorphic graph.
The isomorphism acts on vertices by the transporting automorphism.
-/

namespace OMA.S_arxiv_2611_28659

structure Valid {G : Type} [Group G] (a : G ≃* G) (S : Set G) : Prop where
  involution : Function.Involutive a
  loopless : ∀ g, a g⁻¹ * g ∉ S
  symmetric : ∀ g h, a g⁻¹ * h ∈ S → a h⁻¹ * g ∈ S

def graph {G : Type} [Group G] (a : G ≃* G) (S : Set G) (h : Valid a S) :
    SimpleGraph G where
  Adj x y := a x⁻¹ * y ∈ S
  symm := ⟨fun x y => h.symmetric x y⟩
  loopless := ⟨h.loopless⟩

def conjugate {G : Type} [Group G] (a b : G ≃* G) : G ≃* G :=
  (b.symm.trans a).trans b

theorem main :
    ∀ (G : Type) [Group G] (a b : G ≃* G) (S : Set G) (h : Valid a S),
      ∃ h' : Valid (conjugate a b) (b '' S),
        ∃ e : graph a S h ≃g graph (conjugate a b) (b '' S) h',
          ∀ x, e x = b x := by
  sorry

end OMA.S_arxiv_2611_28659