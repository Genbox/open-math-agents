import Mathlib

namespace OMA.S_mo_265674

/-- https://mathoverflow.net/questions/265674
Each mixed-integer linear equality constraint can be replaced by two
linear inequalities, preserving the feasible set and therefore every
objective value. This gives an exact formulation-level explanation for
using inequalities only; it makes no claim about a solver's internals. -/
theorem main (n m q : ℕ) (C : Fin q → Fin n → ℝ)
    (D : Fin q → Fin m → ℝ) (gamma : Fin q → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℤ) :
    (∀ i, (∑ j, C i j * x j) + (∑ j, D i j * (y j : ℝ)) = gamma i) ↔
    (∀ i, (∑ j, C i j * x j) + (∑ j, D i j * (y j : ℝ)) ≤ gamma i ∧
      -(∑ j, C i j * x j) - (∑ j, D i j * (y j : ℝ)) ≤ -gamma i) := by
  sorry

end OMA.S_mo_265674