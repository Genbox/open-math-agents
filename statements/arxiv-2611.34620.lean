import Mathlib

/-!
# Earliest-available packing in a path square

Source: https://arxiv.org/abs/2611.34620, Lemma 2.39, first assertion,
by Jing Zhang and Yuan Li.

Available vertices are a finite subset of the integer line. Independence
in the induced path square means that successive selected vertices are
at distance at least three. The earliest-available rule outputs a maximum
independent set.
-/

namespace OMA.S_arxiv_2611_34620

def Independent (t : Finset ℤ) : Prop :=
  ∀ ⦃x y⦄, x ∈ t → y ∈ t → x < y → x + 3 ≤ y

def after (s : Finset ℤ) (x : ℤ) : Finset ℤ :=
  s.filter (fun y => x + 3 ≤ y)

inductive Greedy : Finset ℤ → Finset ℤ → Prop where
  | empty : Greedy ∅ ∅
  | select {s t : Finset ℤ} {x : ℤ}
      (hx : x ∈ s) (hfirst : ∀ y ∈ s, x ≤ y)
      (hrest : Greedy (after s x) t) : Greedy s (insert x t)

theorem main :
    (∀ s : Finset ℤ, ∃ t, Greedy s t) ∧
    (∀ s t : Finset ℤ, Greedy s t →
      t ⊆ s ∧ Independent t ∧
        ∀ u : Finset ℤ, u ⊆ s → Independent u → u.card ≤ t.card) := by
  sorry

end OMA.S_arxiv_2611_34620