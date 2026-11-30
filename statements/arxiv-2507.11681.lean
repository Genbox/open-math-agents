import Mathlib

/-!
# The 1-Visit problem: the identity schedule and the discretized sequence

Source: https://arxiv.org/abs/2507.11681, Lemma 1 and Lemma 2 (Section 3, "The 1-Visit problem")
of "Finite Pinwheel Scheduling: the k-Visits Problem".

Instance: a non-decreasing sequence of positive integers (deadlines) d_1 <= ... <= d_n. A
schedule for k = 1 (Definition 4) lists every node 1..n exactly once in positions 1..n so that
each node i is visited at a position at most d_i (the first visit may be at most d_i positions
after the beginning, position 0).

The discretized sequence (Definition 5) is a_n = d_n and a_i = min(a_{i+1} - 1, d_i) for i < n.

The theorem states both lemmas together:
* Lemma 1: if a feasible schedule exists, then the schedule 1, 2, ..., n is feasible;
* Lemma 2: a feasible schedule exists if and only if every a_i is strictly positive.

Modelling notes. Nodes and positions are natural numbers in `Set.Icc 1 n`. A schedule is a map
`s` from positions to nodes that is a bijection of `Set.Icc 1 n` (each node exactly once) with
`p <= d (s p)` for every position p. The discretized sequence is a function into the integers
(so that the subtraction a_{i+1} - 1 is the true one). Only k = 1 is covered; the paper's
results on 2-Visits are not formalized.
-/

namespace OMA.S_arxiv_2507_11681

/-- A feasible 1-Visit schedule: position `p` visits node `s p`; every node occurs exactly once
and node `s p` is visited at position `p ≤ d (s p)`. -/
def Feasible (n : ℕ) (d : ℕ → ℕ) (s : ℕ → ℕ) : Prop :=
  Set.BijOn s (Set.Icc 1 n) (Set.Icc 1 n) ∧ ∀ p ∈ Set.Icc 1 n, p ≤ d (s p)

/-- The discretized sequence `a_i` of the deadlines `d_1, ..., d_n` (Definition 5). -/
def disc (d : ℕ → ℕ) (n : ℕ) (i : ℕ) : ℤ :=
  if i < n then min (disc d n (i + 1) - 1) (d i) else d i
termination_by n - i

theorem main : ∀ (n : ℕ) (d : ℕ → ℕ),
    (∀ i ∈ Set.Icc 1 n, 1 ≤ d i) →
    (∀ i ∈ Set.Icc 1 n, ∀ j ∈ Set.Icc 1 n, i ≤ j → d i ≤ d j) →
    ((∃ s, Feasible n d s) ↔ ∀ i ∈ Set.Icc 1 n, 0 < disc d n i) ∧
    ((∃ s, Feasible n d s) → Feasible n d id) := by
  sorry

end OMA.S_arxiv_2507_11681
