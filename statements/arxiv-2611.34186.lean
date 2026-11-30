import Mathlib

/-!
# Derivative of a rational dynamical map
Source: https://arxiv.org/abs/2611.34186, proof of Lemma 6
Authors: Ayesha Bennett, Holly Krieger
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the displayed derivative formula for the rational function
where both denominator factors are nonzero. The dynamical and spectral bounds
are not asserted here.
-/

namespace OMA.S_arxiv_2611_34186

theorem main :
    ∀ (r x : ℝ), x^2-r^2+r-1 ≠ 0 → x^2-r^2-r-1 ≠ 0 →
      HasDerivAt (fun y : ℝ => (r^2+1-2*y^2) /
        ((y^2-r^2+r-1)*(y^2-r^2-r-1)))
        (4*x*(x^2-1)*(x^2-r^2) /
          ((x^2-r^2+r-1)^2*(x^2-r^2-r-1)^2)) x := by
  sorry

end OMA.S_arxiv_2611_34186