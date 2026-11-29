import Mathlib

/-!
# A constant-matrix counterexample

In the question, take A(t) = I and take B,C to be constant 2×2 matrices
with C = B⁻¹. This formalizes such determinant-one matrices for which
B(Bᵀ)⁻¹ = B Cᵀ is not I. Hence the proposed necessity of the two separate
identities fails already for constant series.

Source: https://mathoverflow.net/questions/208366
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_208366

theorem main : ∃ B C : Matrix (Fin 2) (Fin 2) ℂ,
    B.det = 1 ∧ C.det = 1 ∧ B * C = 1 ∧ C * B = 1 ∧ B * C.transpose ≠ 1 := by sorry

end OMA.S_mo_208366