import Mathlib

/-!
# Idempotence criteria for lazy cellular automata

Source: https://arxiv.org/abs/2610.11811, Lemma 2.6
Authors: Edgar Alcalá-Arroyo, Alonso Castillo-Ramirez, Maria G. Magaña-Chávez,
and Luguis de los Santos Baños.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

A lazy cellular automaton is non-idempotent exactly when its active pattern
appears in the image of a configuration. We use the paper's right-translation
convention, with the pattern represented by a total function restricted to S.
-/
namespace OMA.S_arxiv_2610_11811

noncomputable def step {G A : Type*} [Group G] (S : Set G) (p : G → A)
    (a : A) (x : G → A) (g : G) : A :=
  by
    classical
    exact if ∀ s ∈ S, x (s*g) = p s then a else x g

theorem main : ∀ {G A : Type*} [Group G] (S : Set G) (p : G → A) (a : A),
    1 ∈ S → a ≠ p 1 →
    ((¬ ∀ x : G → A, step S p a (step S p a x) = step S p a x) ↔
      ∃ (x : G → A) (g : G), ∀ s ∈ S, step S p a x (s*g) = p s) := by
  sorry
end OMA.S_arxiv_2610_11811