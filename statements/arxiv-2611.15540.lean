import Mathlib

/-!
# Bijections preserving principal lower sets
G. Militaru, Lemma 3.1: if two bijections of finite posets satisfy
α(↓x)=↓β(x), then they coincide and α is an order isomorphism.
The conclusion is expressed as equality of the maps and equivalence of
all order comparisons.
Source: https://arxiv.org/abs/2611.15540, Lemma 3.1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2611_15540

theorem main : ∀ (P Q : Type*) [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    (a b : P → Q), Function.Bijective a → Function.Bijective b →
    (∀ x, a '' Set.Iic x = Set.Iic (b x)) →
    a = b ∧ ∀ x y, x ≤ y ↔ a x ≤ a y := by sorry
end OMA.S_arxiv_2611_15540