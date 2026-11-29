import Mathlib

/-!
# Beyond geometric lattices: pseudo-atoms and redundant join representations

Source: https://arxiv.org/abs/2611.25741, Theorem 3.11.
Author: Giovanni Rossi.

For the face lattice of the permutohedron, rank is modular whenever the meet lies above bottom. We use the paper's equivalent cut-set representation: a non-bottom element is a chain of nonempty proper subsets, join is intersection, and a meet above bottom is union. The union being a chain expresses precisely the hypothesis that the meet is above bottom.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_25741

open Finset

def IsCuts {n : ℕ} (C : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ C, A.Nonempty ∧ A ≠ univ) ∧
  (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A)

def rank {n : ℕ} (C : Finset (Finset (Fin n))) : ℤ :=
  (n : ℤ) - 1 - C.card

theorem main : ∀ (n : ℕ) (C D : Finset (Finset (Fin n))),
    2 ≤ n → IsCuts C → IsCuts D → IsCuts (C ∪ D) →
    rank C + rank D = rank (C ∩ D) + rank (C ∪ D) := by
  sorry

end OMA.S_arxiv_2611_25741