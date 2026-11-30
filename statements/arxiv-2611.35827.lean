import Mathlib

/-!
# Joining strong starters
Source: https://arxiv.org/abs/2611.35827, Lemma 3.2
Authors: Xiaomiao Wang, Tao Feng, Hengrui Liu, Weiyi Sun
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the construction joining strong starters on two disjoint
regions. In particular, it applies to a subgroup away from zero and its
complement. Pairs are represented in a fixed orientation.
-/

namespace OMA.S_arxiv_2611_35827

structure StrongOn {G : Type} [AddCommGroup G] (A : Set G) (P : Set (G × G)) : Prop where
  endpoints : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2
  cover : ∀ x ∈ A, ∃! p, p ∈ P ∧ (x = p.1 ∨ x = p.2)
  diff_mem : ∀ p ∈ P, p.1 - p.2 ∈ A ∧ p.2 - p.1 ∈ A
  diff_cover : ∀ x ∈ A, ∃! p, p ∈ P ∧ (x = p.1 - p.2 ∨ x = p.2 - p.1)
  sum_mem : ∀ p ∈ P, p.1 + p.2 ∈ A
  sum_unique : ∀ p ∈ P, ∀ q ∈ P, p.1 + p.2 = q.1 + q.2 → p = q

theorem main :
    ∀ {G : Type} [AddCommGroup G] (A B : Set G) (P Q : Set (G × G)),
      Disjoint A B → StrongOn A P → StrongOn B Q →
      StrongOn (A ∪ B) (P ∪ Q) := by
  sorry

end OMA.S_arxiv_2611_35827