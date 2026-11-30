import Mathlib

/-!
# A uniform-convergence obstruction for a convex function

Source: https://mathoverflow.net/questions/355614

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The convex function |x| has derivative -1 for x<0 and 1 for x>0.
No continuous function is uniformly within 1/2 of this derivative away
from zero. In particular, continuous derivatives of smooth mollifications
cannot converge uniformly to it on any neighborhood of zero. The theorem
is the underlying obstruction and does not formalize mollification.
-/
namespace OMA.S_mo_355614

theorem main : ∀ (h : ℝ → ℝ) (r : ℝ), Continuous h → 0 < r →
    ¬ (∀ x : ℝ, |x| < r → x ≠ 0 → |h x - (if x < 0 then -1 else 1)| < 1/2) := by
  sorry
end OMA.S_mo_355614