import Mathlib

/-!
# Accumulation from dense approximation

Source: https://arxiv.org/abs/2611.27937, Lemma 2.5.
Authors: Francesco Belardo, Callum Huntington, Elismar R. Oliveira, and Vilmar Trevisan.

If an open real interval is contained in the closure of a set, every point
of the closed interval is an accumulation point of that set. Accumulation
is expressed by the derived set.
-/

namespace OMA.S_arxiv_2611_27937

theorem main : ∀ (E : Set ℝ) (L U : ℝ), L < U →
    Set.Ioo L U ⊆ closure E → Set.Icc L U ⊆ derivedSet E := by
  sorry

end OMA.S_arxiv_2611_27937