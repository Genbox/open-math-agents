import Mathlib

/-!
# Parity of the crossing edges of a cycle

Source: https://arxiv.org/abs/2611.36289, Lemma 19.
Authors: Amotz Bar-Noy, David Peleg, and Dror Rawitz.

A closed walk crosses between the two sides of a vertex partition an even
number of times. The walk is encoded by the list of sides visited, so the
result applies to cycles and also to walks that repeat vertices or edges.
-/

namespace OMA.S_arxiv_2611_36289

def crossings : List Bool → ℕ
  | a :: b :: rest => (if a = b then 0 else 1) + crossings (b :: rest)
  | _ => 0

theorem main : ∀ (a : Bool) (xs : List Bool),
    Even (crossings (a :: xs ++ [a])) := by
  sorry

end OMA.S_arxiv_2611_36289