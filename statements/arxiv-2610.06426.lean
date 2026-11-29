import Mathlib

/-!
# Trace ideals and ideal quotients of numerical semigroups
Lemma 63 of “Reflexive ideals of a numerical semigroup”: an ideal contained
in a numerical semigroup is a trace ideal exactly when I - I = S - I.
Here A - B denotes {x | x + B ⊆ A}, and trace(I) = I + (S - I).
The proof works for arbitrary subsets of an additive commutative group;
the conductor assumption in the paper is not needed for the equivalence.
Source: https://arxiv.org/abs/2610.06426, Lemma 63
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2610_06426

def quotient {G : Type*} [AddCommGroup G] (A B : Set G) : Set G :=
  {x | ∀ b ∈ B, x + b ∈ A}

def trace {G : Type*} [AddCommGroup G] (S I : Set G) : Set G :=
  {x | ∃ i ∈ I, ∃ y ∈ quotient S I, x = i + y}

theorem main : ∀ (G : Type*) [AddCommGroup G] (S I : Set G),
    I ⊆ S → (trace S I = I ↔ quotient I I = quotient S I) := by sorry

end OMA.S_arxiv_2610_06426