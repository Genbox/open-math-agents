import Mathlib

open scoped BigOperators

/-!
# The support bound for the convexity index of an integer partition

Source: https://arxiv.org/abs/2611.24835, Proposition 1, by Vladimir A. Shlyk.

A partition is represented by its multiplicities, with the coordinate
indexed by i counting parts of size i + 1. The convexity index uses
convex combinations of partitions distinct from the given partition.
-/

namespace OMA.S_arxiv_2611_24835

def partVector (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i, ∃ a : ℕ, x i = a) ∧ ∑ i, ((i.val + 1 : ℕ) : ℝ) * x i = n

def alternatives (n : ℕ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | partVector n y ∧ y ≠ x}

def hasIndex (n : ℕ) (x : Fin n → ℝ) (k : ℕ) : Prop :=
  (∃ t : Finset (Fin n → ℝ),
    (↑t : Set (Fin n → ℝ)) ⊆ alternatives n x ∧ x ∈ convexHull ℝ ↑t ∧ t.card = k) ∧
  (∀ t : Finset (Fin n → ℝ),
    (↑t : Set (Fin n → ℝ)) ⊆ alternatives n x → x ∈ convexHull ℝ ↑t → k ≤ t.card)

noncomputable def support (n : ℕ) (x : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => x i ≠ 0)

theorem main : ∀ (n k : ℕ) (x : Fin n → ℝ), 0 < n → partVector n x →
    hasIndex n x k → k ≤ (support n x).card := by
  sorry

end OMA.S_arxiv_2611_24835