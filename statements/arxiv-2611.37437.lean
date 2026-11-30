import Mathlib

/-!
# Joint reservation of EV charging ports: full-service feasibility

Source: https://arxiv.org/abs/2611.37437, Theorem 1.
Authors: Luca Ambrosino, Hong T. M. Chu, Laurent El Ghaoui, Giuseppe C. Calafiore.

Ports `i` and vehicles `j` form a finite bipartite setting. A pair is acceptable
(equation (4)) when the connector is compatible (`h i j`), the port is within the vehicle's
travel limit (`d i j ≤ r j`) and the tariff respects the charging budget (`p i ≤ cap j`; the
paper's budget screening, here given directly as a tariff cap per vehicle).
A reservation is a 0/1 matrix `X` supported on acceptable pairs, giving every vehicle exactly one
port and every port at most one vehicle (model (3)). Theorem 1: such a reservation exists iff
Hall's condition `|S| ≤ |Γ(S)|` holds for every group of vehicles `S`, where `Γ(S)` is the set
of ports acceptable to at least one vehicle in `S`.

NOT covered: the costs and the optimization problem (6), maximum service, algorithms.
-/

namespace OMA.S_arxiv_2611_37437

/-- Acceptable pairs of equation (4): compatibility, travel limit, tariff within budget. -/
noncomputable def accept {I J : Type} (h : I → J → Bool) (d : I → J → ℝ) (r : J → ℝ)
    (p : I → ℝ) (cap : J → ℝ) (i : I) (j : J) : Bool :=
  h i j && decide (d i j ≤ r j) && decide (p i ≤ cap j)

theorem main : ∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (h : I → J → Bool) (d : I → J → ℝ) (r : J → ℝ) (p : I → ℝ) (cap : J → ℝ),
    (∃ X : I → J → ℕ,
        (∀ i j, X i j ≤ if accept h d r p cap i j = true then 1 else 0) ∧
        (∀ j, ∑ i, X i j = 1) ∧ (∀ i, ∑ j, X i j ≤ 1)) ↔
      (∀ S : Finset J, S.card ≤
        (Finset.univ.filter (fun i => ∃ j ∈ S, accept h d r p cap i j = true)).card) := by
  sorry

end OMA.S_arxiv_2611_37437
