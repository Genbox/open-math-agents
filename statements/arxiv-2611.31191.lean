import Mathlib

/-!
# A four-cycle retract obstructs one-cop capture

Source: https://arxiv.org/abs/2611.31191, Lemma 2, by Rajat Adak.

A legal move stays at the current vertex or follows an edge. The cop
moves first in each round. A retraction onto a four-cycle allows the
robber to stay opposite the cop's projected position after every round,
so the cop cannot guarantee capture in any number of moves.
-/

namespace OMA.S_arxiv_2611_31191

def Step {V : Type} (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

def CycleStep (x y : ZMod 4) : Prop := y = x ∨ y = x + 1 ∨ y = x - 1

def CapturesWithin {V : Type} (G : SimpleGraph V) : ℕ → V → V → Prop
  | 0, c, r => c = r
  | k + 1, c, r => c = r ∨ ∃ c', Step G c c' ∧
      (c' = r ∨ ∀ r', Step G r r' → CapturesWithin G k c' r')

def CopWin {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c, ∀ r, ∃ k, CapturesWithin G k c r

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (cycle : ZMod 4 ↪ V)
      (retract : V → ZMod 4),
      (∀ i, G.Adj (cycle i) (cycle (i + 1))) →
      (∀ i, retract (cycle i) = i) →
      (∀ x y, G.Adj x y → CycleStep (retract x) (retract y)) →
      ¬ CopWin G := by
  sorry

end OMA.S_arxiv_2611_31191