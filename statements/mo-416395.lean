import Mathlib

namespace OMA.S_mo_416395

/-- Source: https://mathoverflow.net/questions/416395
A conditional comparison test for the inverse-eigenvalue series: a positive
sequence with `lambda k ^ 2 ≥ k+1` has summable inverse fourth powers. This
reduces the requested convergence to a quantitative lower bound; no such
bound is proved here for the eigenvalues of a manifold. -/
theorem main (lambda : ℕ → ℝ)
    (h : ∀ k, 0 < lambda k ∧ (k : ℝ) + 1 ≤ lambda k ^ 2) :
    Summable (fun k => 1 / lambda k ^ 4) := by
  sorry

end OMA.S_mo_416395