import Mathlib

/-!
# Multiplicity and left-half occurrences in Pascal's triangle

Source: https://arxiv.org/abs/2611.34736, Lemma 3.5, by Amir Leshem and Eitan Sayag.

A value at least three occurs more than four times exactly when
it has at least two non-edge occurrences in the left half of Pascal's
triangle. Every interior entry in row n is at least n, so only rows
through a can contain an occurrence of a.
-/

namespace OMA.S_arxiv_2611_34736

def occurrences (a : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (a + 1) ×ˢ Finset.range (a + 1)).filter
    (fun p => 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1.choose p.2 = a)

def leftInterior (a : ℕ) : Finset (ℕ × ℕ) :=
  (occurrences a).filter (fun p => 2 ≤ p.2 ∧ 2 * p.2 ≤ p.1)

def reflect (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.1 - p.2)

theorem main : ∀ a : ℕ, 3 ≤ a →
    (4 < (occurrences a).card ↔ 2 ≤ (leftInterior a).card) := by
  sorry

end OMA.S_arxiv_2611_34736