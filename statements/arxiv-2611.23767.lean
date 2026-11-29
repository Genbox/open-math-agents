import Mathlib

open scoped BigOperators

/-!
# A quadratic character sum over a finite field

Source: https://arxiv.org/abs/2611.23767, Lemma 2.1, by Dan Ismailescu,
Sunwoo Lee and Terry Lee.

For a nonzero field element r, the quadratic character summed over
the values s squared minus r is minus one.
-/

namespace OMA.S_arxiv_2611_23767

def solutionPairs {F : Type} [Field F] (r : F) :=
  {p : F × F // p.2 ^ 2 = p.1 ^ 2 - r}

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
    ∀ r : F, r ≠ 0 → ∑ s : F, quadraticChar F (s ^ 2 - r) = -1 := by
  sorry

end OMA.S_arxiv_2611_23767