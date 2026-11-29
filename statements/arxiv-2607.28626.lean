import Mathlib

/-!
# A monoid of binary operations

Source: https://arxiv.org/abs/2607.28626, Proposition 3.9.

The operation on binary operations given by composing at the first argument
is associative and has the first projection as a two-sided identity.
-/

namespace OMA.S_arxiv_2607_28626

def compose {X : Type} (f g : X → X → X) : X → X → X :=
  fun a b => g (f a b) b

def identity {X : Type} : X → X → X := fun a _ => a

theorem main : ∀ (X : Type) (f g h : X → X → X),
    compose (compose f g) h = compose f (compose g h) ∧
    compose f identity = f ∧ compose identity f = f := by
  sorry

end OMA.S_arxiv_2607_28626