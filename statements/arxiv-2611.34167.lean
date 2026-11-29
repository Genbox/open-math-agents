import Mathlib

/-!
# Informed vertices in the standard Knödel broadcast

Source: https://arxiv.org/abs/2611.34167, Lemma 3.2, by Sirma Cagil Altay,
Mohammadhossein Fakharan, and Hovhannes A. Harutyunyan.

In the initial increasing-dimension rounds, the informed vertices are
two modular arithmetic progressions. The second progression starts
with the dimension-one neighbour. The round count is r + 1.
-/

namespace OMA.S_arxiv_2611_34167

def neighbour {n : ℕ} (dimension : ℕ) (x : ZMod n) : ZMod n :=
  (2 : ZMod n) ^ dimension - x - 1

def informed {n : ℕ} (origin : ZMod n) : ℕ → Set (ZMod n)
  | 0 => {origin}
  | r + 1 => informed origin r ∪ neighbour (r + 1) '' informed origin r

def progressions {n : ℕ} (origin : ZMod n) (r : ℕ) : Set (ZMod n) :=
  {x | (∃ p : ℕ, p < 2 ^ r ∧ x = 2 * (p : ZMod n) + origin) ∨
       (∃ p : ℕ, p < 2 ^ r ∧ x = 2 * (p : ZMod n) + 1 - origin)}

theorem main :
    ∀ n k r : ℕ, Even n → 2 ^ (k - 1) < n → n < 2 ^ k → r + 1 < k →
      ∀ u : ZMod n, informed u (r + 1) = progressions u r := by
  sorry

end OMA.S_arxiv_2611_34167