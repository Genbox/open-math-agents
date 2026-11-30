import Mathlib

/-!
# Trace of the permutation displacement matrix

Source: https://arxiv.org/abs/2603.22360, Proposition 2.3.
Author: Jean-Christophe Pain.

The trace of the Toeplitz matrix of displacement counts is the number of
indices times the number of fixed points of the permutation.
-/

namespace OMA.S_arxiv_2603_22360

def displacementCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℤ) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (i.val : ℤ) - (σ i).val = k).card

def displacementMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun i j => displacementCount σ ((i.val : ℤ) - j.val)

theorem main : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    Matrix.trace (displacementMatrix σ) =
      n * (Finset.univ.filter fun i => σ i = i).card := by
  sorry

end OMA.S_arxiv_2603_22360