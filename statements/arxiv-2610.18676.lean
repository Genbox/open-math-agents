import Mathlib

/-!
# Constructions and automorphisms of quandles

Source: https://arxiv.org/abs/2610.18676, Lemma 5.2
Authors: Valeriy G. Bardakov and Birama Sangare.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The core quandle of an abelian group is medial. Here the group is written
additively and its core operation is x ▷ y = y - x + y.
-/
namespace OMA.S_arxiv_2610_18676

def core {G : Type*} [AddCommGroup G] (x y : G) : G := y-x+y

theorem main : ∀ {G : Type*} [AddCommGroup G] (a b c d : G),
    core (core a b) (core c d) = core (core a c) (core b d) := by
  sorry
end OMA.S_arxiv_2610_18676