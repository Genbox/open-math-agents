import Mathlib

/-!
# Consecutive cycle sums

Source: https://arxiv.org/abs/2610.08889, Lemma 1
Authors: Jessica Marotti and Jonathan Needleman.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For a wrap arc W = {1,...,i} ∪ {j,...,n} with i+1 < j, its complement
in {1,...,n} is the standard arc {i+1,...,j-1}. Its sum and the wrap
sum add to the nth triangular number, equivalently the complement sum is
Tₙ minus the wrap sum.
-/
namespace OMA.S_arxiv_2610_08889

def wrap (n i j : ℕ) : Finset ℕ := Finset.Icc 1 i ∪ Finset.Icc j n

theorem main : ∀ n i j : ℕ, 1 ≤ i → i+1 < j → j ≤ n →
    Finset.Icc 1 n \ wrap n i j = Finset.Icc (i+1) (j-1) ∧
    (∑ x ∈ Finset.Icc (i+1) (j-1), x) + (∑ x ∈ wrap n i j, x) =
      ∑ x ∈ Finset.Icc 1 n, x := by
  sorry
end OMA.S_arxiv_2610_08889