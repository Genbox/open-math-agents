import Mathlib

/-!
# Symmetry persists under equivariant dynamics

Source: https://arxiv.org/abs/2611.15751, Theorem 8.1.
Authors: Peter Banda, John Caughman, and Tobi Lehman.

Every symmetry of a configuration remains a symmetry after any number of
applications of a transformation commuting with the symmetries. This
generalizes translation-equivariant cellular automata to arbitrary actions.
-/

namespace OMA.S_arxiv_2611_15751

theorem main : ∀ {T X : Type} (act : T → X → X) (f : X → X)
    (heq : ∀ t x, act t (f x) = f (act t x)) (x : X),
    ∀ n t, act t x = x → act t ((f^[n]) x) = (f^[n]) x := by
  sorry

end OMA.S_arxiv_2611_15751