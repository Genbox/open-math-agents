import Mathlib

/-!
# Iterated differences of polynomials

Source: https://arxiv.org/abs/2610.34775, Proposition 2.2.2.

The d-th forward difference of a degree-d polynomial is its leading coefficient
times d factorial, and its next forward difference vanishes. The degree-reduction
assertion is omitted.
-/

namespace OMA.S_arxiv_2610_34775

theorem main : ∀ P : Polynomial ℝ,
    (fwdDiff 1)^[P.natDegree] P.eval =
      (fun _ => P.leadingCoeff * P.natDegree.factorial) ∧
    (fwdDiff 1)^[P.natDegree + 1] P.eval = 0 := by
  sorry

end OMA.S_arxiv_2610_34775