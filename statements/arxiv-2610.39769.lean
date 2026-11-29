import Mathlib

/-!
# Properties of the square defect

Source: https://arxiv.org/abs/2610.39769, Lemma 4.1.

For a unital complex-linear functional, the square defect is invariant under
scalar translation, homogeneous of degree two, and satisfies a polarization identity.
-/

namespace OMA.S_arxiv_2610_39769

def defect {A : Type} [Ring A] [Algebra ℂ A] (φ : A →ₗ[ℂ] ℂ) (a : A) : ℂ :=
  φ (a * a) - φ a * φ a

theorem main : ∀ (A : Type) [Ring A] [Algebra ℂ A] (φ : A →ₗ[ℂ] ℂ),
    φ 1 = 1 → ∀ (a b : A) (z : ℂ),
    defect φ (a + algebraMap ℂ A z) = defect φ a ∧
    defect φ (z • a) = z ^ 2 * defect φ a ∧
    defect φ (a + b) = defect φ a + defect φ b + φ (a * b + b * a) - 2 * φ a * φ b := by
  sorry

end OMA.S_arxiv_2610_39769