import Mathlib

/-!
# Level weight sums in the semi-Fibonacci partition tree

Source: https://arxiv.org/abs/2611.25331, Proposition 7.3,
by Andrés R. Moreno and José L. Ramírez.

The root has the single part one. The left child doubles all
parts. The right child adds a unit part when the weight is even
and otherwise increases the unique odd part by two. The list at a
fixed depth counts every tree vertex once.
-/

namespace OMA.S_arxiv_2611_25331

def left (p : List ℕ) : List ℕ := p.map (fun x => 2 * x)

def incrementOdd (p : List ℕ) : List ℕ :=
  p.map (fun x => if x % 2 = 1 then x + 2 else x)

def right (p : List ℕ) : List ℕ :=
  if p.sum % 2 = 0 then 1 :: p else incrementOdd p

def level : ℕ → List (List ℕ)
  | 0 => [[1]]
  | d + 1 => (level d).map left ++ (level d).map right

def totalWeight (d : ℕ) : ℕ := ((level d).map List.sum).sum

def averageWeight (d : ℕ) : ℚ := (totalWeight d : ℚ) / ((level d).length : ℚ)

theorem main :
    ∀ d : ℕ, 1 ≤ d →
      totalWeight d = 8 * 3 ^ (d - 1) - 3 * 2 ^ (d - 1) ∧
      averageWeight d = 4 * (3 / 2 : ℚ) ^ (d - 1) - 3 / 2 := by
  sorry

end OMA.S_arxiv_2611_25331