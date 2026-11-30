import Mathlib

/-!
# Conservation in a five-compartment model

Source: https://arxiv.org/abs/2611.36497, Lemma 1.
Authors: M. Soledad Aronna, Mariana Bergonzi, and Ernesto Kofman.

When the compartment derivatives have the stated transfer form and the
two fractions sum to one, the total population is constant. The derivative
of the active population is the difference between inflow and outflow.
The statement assumes the derivative equations hold on the whole real line.
-/

namespace OMA.S_arxiv_2611_36497

theorem main : ∀ (ps s i r pr a b c d : ℝ → ℝ) (p q : ℝ),
    p + q = 1 →
    (∀ t, HasDerivAt ps (-a t) t) →
    (∀ t, HasDerivAt s (a t - b t - p*c t) t) →
    (∀ t, HasDerivAt i (b t - d t) t) →
    (∀ t, HasDerivAt r (d t - q*c t) t) →
    (∀ t, HasDerivAt pr (c t) t) →
    ∀ t, ps t + s t + i t + r t + pr t =
        ps 0 + s 0 + i 0 + r 0 + pr 0 ∧
      HasDerivAt (s + i + r) (a t - c t) t := by
  sorry

end OMA.S_arxiv_2611_36497