import Mathlib

/-!
# Dilation of the smoothing kernels for p-circle domains

Source: https://arxiv.org/abs/2611.26769, equation (2.3), Masaya Kitajima.

The one-dimensional kernel is defined by the inverse Fourier integral
in (2.2), and the two-dimensional kernel is its product in the two
coordinates. Both obey the stated dilation identities.
-/

namespace OMA.S_arxiv_2611_26769

noncomputable def integrand (p t x ξ : ℝ) : ℂ :=
  (Real.exp (-(t * |ξ| ^ p)) : ℂ) *
    Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)

noncomputable def kernel (p t x : ℝ) : ℂ :=
  ∫ ξ : ℝ, integrand p t x ξ

noncomputable def productKernel (p t x y : ℝ) : ℂ :=
  kernel p t x * kernel p t y

theorem main : ∀ (p : ℝ), 0 < p → p ≤ 2 → ∀ (t : ℝ), 0 < t →
    (∀ x : ℝ, kernel p t x = t ^ (-1 / p) • kernel p 1 (t ^ (-1 / p) * x)) ∧
    (∀ x y : ℝ, productKernel p t x y =
      t ^ (-2 / p) • productKernel p 1 (t ^ (-1 / p) * x) (t ^ (-1 / p) * y)) := by
  sorry

end OMA.S_arxiv_2611_26769