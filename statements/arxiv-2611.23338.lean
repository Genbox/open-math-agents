import Mathlib

/-!
# Sumsets of bidirectional ballot sets

Source: https://arxiv.org/abs/2611.23338, Lemma 3.1
Author: Tahsin Khan.

A bidirectional ballot set occupies strictly more than half of every nonempty
prefix and suffix of the interval. The sumset of any two such sets is the
entire interval from zero to twice its last position.
-/

namespace OMA.S_arxiv_2611_23338

open scoped Pointwise

open Finset

def Ballot (h : ℤ) (E : Finset ℤ) : Prop :=
  E ⊆ Icc 0 (h - 1) ∧
  ∀ q : ℤ, 0 < q → q ≤ h →
    q < 2 * ((E ∩ Icc 0 (q - 1)).card : ℤ) ∧
    q < 2 * ((E ∩ Icc (h - q) (h - 1)).card : ℤ)

theorem main : ∀ (h : ℤ) (E F : Finset ℤ), 0 ≤ h → Ballot h E → Ballot h F →
    E + F = Icc 0 (2 * h - 2) := by
  sorry

end OMA.S_arxiv_2611_23338