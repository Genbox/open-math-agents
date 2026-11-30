import Mathlib

/-!
# Bounds for sums of adjacent gaps
Source: https://arxiv.org/abs/2611.35240, Theorem 3, inequality (4)
Author: Rafael A. Gonzalez Castillo
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the two-sided area bound for arbitrary nonnegative real gap
sequences. Prime gaps are a special case. The Cauchy--Schwarz bound and the
geometric interpretation are not asserted here.
-/

namespace OMA.S_arxiv_2611_35240

def squareSum (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, (g i)^2

noncomputable def areaSum (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, g i * (g i + g (i+1)) / 2

theorem main :
    ∀ (g : ℕ → ℝ) (n : ℕ), (∀ i, 0 ≤ g i) →
      squareSum g n / 2 ≤ areaSum g n ∧ areaSum g n ≤ squareSum g (n+1) := by
  sorry

end OMA.S_arxiv_2611_35240