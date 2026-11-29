import Mathlib

/-!
# A matrix-valued quotient and a compatible bilinear product on Euclidean vector spaces

Source: https://arxiv.org/abs/2611.28061, Proposition 2.1, Theorem 3.1 and Corollary 3.2 (J. Enrique H. Ramirez).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For `a, b ∈ ℝⁿ` the paper defines the bilinear matrix-valued product
`M(a, b) = (a·b) I + a bᵀ - b aᵀ` and, for `b ≠ 0`, the quotient `E(a, b) = M(a, b) / ‖b‖²`.

`main` (for every dimension `n ≥ 2`) states:
* Proposition 2.1: transport `E(a,b) b = a` and `M(a,b) b = ‖b‖² a`, the diagonal values
  `E(a,a) = I` and `M(a,a) = ‖a‖² I`, the transpose rule `M(b,a) = M(a,b)ᵀ`, and orthogonal
  covariance `M(Qa, Qb) = Q M(a,b) Qᵀ` for every orthogonal matrix `Q`;
* Theorem 3.1: for `a ≠ 0` the equation `M(a, x) = I` has exactly one solution `x`, namely
  `a / ‖a‖²`; moreover `M(a⁻¹, a) = I` and `(a⁻¹)⁻¹ = a` (with `a⁻¹ = a / ‖a‖²`);
* Corollary 3.2: `E(a, b) = M(a, b⁻¹)` for `b ≠ 0`.

Not covered: the uniqueness and minimum-norm characterizations of Sections 4 and 5.
-/

namespace OMA.S_arxiv_2611_28061

open Matrix

/-- The bilinear matrix-valued product `M(a,b) = (a·b) I + a bᵀ - b aᵀ`. -/
def M {n : ℕ} (a b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (a ⬝ᵥ b) • (1 : Matrix (Fin n) (Fin n) ℝ) + vecMulVec a b - vecMulVec b a

/-- The matrix-valued quotient `E(a,b) = M(a,b) / ‖b‖²`. -/
noncomputable def E {n : ℕ} (a b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (b ⬝ᵥ b)⁻¹ • M a b

/-- The vector inverse `a⁻¹ = a / ‖a‖²`. -/
noncomputable def vinv {n : ℕ} (a : Fin n → ℝ) : Fin n → ℝ := (a ⬝ᵥ a)⁻¹ • a

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (∀ a b : Fin n → ℝ, b ≠ 0 → E a b *ᵥ b = a) ∧
      (∀ a b : Fin n → ℝ, M a b *ᵥ b = (b ⬝ᵥ b) • a) ∧
      (∀ a : Fin n → ℝ, a ≠ 0 → E a a = 1) ∧
      (∀ a : Fin n → ℝ, M a a = (a ⬝ᵥ a) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
      (∀ a b : Fin n → ℝ, M b a = (M a b)ᵀ) ∧
      (∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ a b : Fin n → ℝ,
        M (Q *ᵥ a) (Q *ᵥ b) = Q * M a b * Qᵀ) ∧
      (∀ a : Fin n → ℝ, a ≠ 0 → ∀ x : Fin n → ℝ, M a x = 1 ↔ x = vinv a) ∧
      (∀ a : Fin n → ℝ, a ≠ 0 → M (vinv a) a = 1 ∧ vinv (vinv a) = a) ∧
      (∀ a b : Fin n → ℝ, b ≠ 0 → E a b = M a (vinv b)) := by
  sorry

end OMA.S_arxiv_2611_28061
