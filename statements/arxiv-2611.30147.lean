import Mathlib

/-!
# Ordinary rigidity of a pass-equivalent expansion

Source: https://arxiv.org/abs/2611.30147, Theorem 2, by Richard M. Low.

Grundy sequences are specified by their least-excluded-value
recurrences. A pass is available exactly when there is a legal
subtraction. If the ordinary sequence is periodic and the pass
sequence eventually agrees with its translate, an expansion that
preserves the pass sequence also preserves the ordinary sequence.
The move sets may be infinite.
-/

namespace OMA.S_arxiv_2611_30147

def Options (moves : Set ℕ) (f : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {v | ∃ s ∈ moves, s ≤ n ∧ f (n - s) = v}

def IsMex (B : Set ℕ) (k : ℕ) : Prop :=
  k ∉ B ∧ ∀ j < k, j ∈ B

def GrundyPair (moves : Set ℕ) (g h : ℕ → ℕ) : Prop :=
  ∀ n, IsMex (Options moves g n) (g n) ∧
    IsMex (Options moves h n ∪ {v | (∃ s ∈ moves, s ≤ n) ∧ v = g n}) (h n)

theorem main :
    ∀ (S T : Set ℕ) (g h g' h' : ℕ → ℕ) (period offset start : ℕ),
      S.Nonempty → (∀ s ∈ T, 0 < s) → S ⊆ T →
      GrundyPair S g h → GrundyPair T g' h' →
      0 < period → Function.Periodic g period →
      (∀ n ≥ start, h n = g (n + offset)) → h' = h → g' = g := by
  sorry

end OMA.S_arxiv_2611_30147