import Mathlib

/-!
# Expected duration of a two-player suited/unsuited card game (infinite deck)

Source: https://arxiv.org/abs/2611.36725, Theorem 1 and Corollary 1.
Title: Unsuitable Mathematics: From Card Games to Probability.

Two players receive one card per round, each card having a uniformly random suit among `s`
suits, independently (the infinite-deck model). A player is suited if all of the cards he or she
holds have the same suit. The game ends at the first round `T` at which both players are
unsuited.

Formalization notes: the probability space is modelled by counting. After `R` rounds the suit
sequences of the two players form a pair in `(Fin R → Fin s) × (Fin R → Fin s)`, uniformly
distributed, and `endedBy s R` is the proportion of pairs in which neither sequence is constant
(the game has ended by round `R`). The probability mass function is `P(T = R) = endedBy R - endedBy (R-1)`
for `R ≥ 1` (and `0` at `R = 0`). `main` states, for every `s ≥ 2`: the mass function formula (6)
of Theorem 1 (with `P(T = 1) = 0`), that it sums to `1`, and the value
`E[T] = (2 s^2 + 2 s - 1) / (s^2 - 1)` of Corollary 1 as the sum of the series `∑ R P(T = R)`.
The finite-deck results of the paper are not covered.
-/

namespace OMA.S_arxiv_2611_36725

/-- A sequence of suits is suited when all entries are the same suit. -/
def Suited {s R : ℕ} (σ : Fin R → Fin s) : Prop := ∃ j : Fin s, ∀ r, σ r = j

open Classical in
/-- The probability that the game has ended by round `R`: neither player is suited. -/
noncomputable def endedBy (s R : ℕ) : ℝ :=
  ((Finset.univ.filter (fun p : (Fin R → Fin s) × (Fin R → Fin s) =>
      ¬ Suited p.1 ∧ ¬ Suited p.2)).card : ℝ) / (s : ℝ) ^ (2 * R)

/-- The probability mass function of the ending round `T`. -/
noncomputable def pmfT (s : ℕ) (R : ℕ) : ℝ :=
  if R = 0 then 0 else endedBy s R - endedBy s (R - 1)

theorem main : ∀ s : ℕ, 2 ≤ s →
    pmfT s 1 = 0 ∧
    (∀ R : ℕ, 2 ≤ R → pmfT s R =
      2 * ((s : ℝ) - 1) / (s : ℝ) ^ (R - 1) - ((s : ℝ) ^ 2 - 1) / (s : ℝ) ^ (2 * R - 2)) ∧
    HasSum (fun R : ℕ => pmfT s R) 1 ∧
    HasSum (fun R : ℕ => (R : ℝ) * pmfT s R)
      ((2 * (s : ℝ) ^ 2 + 2 * s - 1) / ((s : ℝ) ^ 2 - 1)) := by
  sorry

end OMA.S_arxiv_2611_36725
