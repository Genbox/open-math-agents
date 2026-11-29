import Mathlib

/-!
# Bound on a locking chain

Source: https://arxiv.org/abs/2604.05219, Lemma 2.1.

Each move locks a different owned gift. If at least one of n gifts remains
unowned, the chain contains at most n - 1 moves.
-/

namespace OMA.S_arxiv_2604_05219

theorem main : ∀ (n : ℕ) (owned : Finset (Fin n)) (moves : List (Fin n)),
    owned.card < n → moves.Nodup → (∀ g ∈ moves, g ∈ owned) →
    moves.length ≤ n - 1 := by
  sorry

end OMA.S_arxiv_2604_05219