import Mathlib

/-!
# The Optimal Coefficients-Based Criterion for Primitive Quadratic Polynomials over Finite Fields

Source: https://arxiv.org/abs/2608.01327, Lemma 4.3.
Authors: Hongfeng Wu and Li Zhu.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

If a power of an element of a finite group has full group order, then
the element itself has full order and its exponent is coprime to that order.
The cyclicity and positive-exponent hypotheses are unnecessary.
-/
namespace OMA.S_arxiv_2608_01327

theorem main : ∀ {G : Type*} [Group G] [Fintype G] (g : G) (t : ℕ) (h : orderOf (g^t) = Fintype.card G),
    orderOf g = Fintype.card G ∧ Nat.Coprime (Fintype.card G) t := by
  sorry
end OMA.S_arxiv_2608_01327
