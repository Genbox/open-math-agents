import Mathlib

/-!
# Minimal product sets in finite metacyclic groups

Source: https://arxiv.org/abs/2610.15777, Lemma 2.5
Author: Santiago Jimenez Ramos.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

A subset trio satisfies 1 ∉ ABC. Its cardinality vectors are closed under
permutation and coordinatewise decrease. The two displayed transformations,
cyclic rotation and reversed coordinatewise inversion, generate all coordinate
permutations; the third assertion constructs any coordinatewise decrease.
The proof applies to every finite group.
-/
namespace OMA.S_arxiv_2610_15777

def trio {G : Type} [Group G] (A B C : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a*b*c ≠ 1

theorem main : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (A B C : Finset G), trio A B C →
    trio B C A ∧
    (trio (C.image Inv.inv) (B.image Inv.inv) (A.image Inv.inv) ∧
     (C.image Inv.inv).card = C.card ∧ (B.image Inv.inv).card = B.card ∧
     (A.image Inv.inv).card = A.card) ∧
    (∀ a b c : ℕ, a ≤ A.card → b ≤ B.card → c ≤ C.card →
      ∃ A' B' C' : Finset G, A'.card = a ∧ B'.card = b ∧ C'.card = c ∧ trio A' B' C') := by
  sorry
end OMA.S_arxiv_2610_15777