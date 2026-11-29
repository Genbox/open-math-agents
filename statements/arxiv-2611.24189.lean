import Mathlib

open scoped BigOperators

/-!
# Sharp infinite variation bound on a complete graph

Source: https://arxiv.org/abs/2611.24189, Theorem 4.3,
Shengzhe Lu and Fayou Zhao.

This is the case p = q = infinity. The infinite variation on a
complete graph is the maximum vertex value minus the minimum. The
centered operator is a maximum of the one-point average and the
whole-graph average, whose coefficient c lies between 1/n and 1.
Each point mass attains the bound with coefficient 1-c.
-/

namespace OMA.S_arxiv_2611_24189

noncomputable def high {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty f

noncomputable def low {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

noncomputable def variation {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) : ℝ :=
  high f - low f

noncomputable def maximal {V : Type} [Fintype V] (c : ℝ) (f : V → ℝ) (v : V) : ℝ :=
  max |f v| (c * ∑ w, |f w|)

def pointMass {V : Type} [DecidableEq V] (v w : V) : ℝ := if w = v then 1 else 0

theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V],
    2 ≤ Fintype.card V → ∀ c : ℝ, 0 ≤ c → c ≤ 1 → 1 ≤ (Fintype.card V : ℝ)*c →
      (∀ f : V → ℝ, variation (maximal c f) ≤ (1-c)*variation f) ∧
      (∀ v : V, variation (pointMass v) = 1 ∧ variation (maximal c (pointMass v)) = 1-c) := by
  sorry

end OMA.S_arxiv_2611_24189