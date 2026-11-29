import Mathlib

/-!
# Restoring the final elementary symmetric function

Source: https://arxiv.org/abs/2611.29860, Lemma 3.4.
Author: Pavlo Pylyavskyy.

For a homogeneous symmetric polynomial over the integers, nonnegative
coefficients in the elementary symmetric functions after setting the final
one to 1 imply nonnegative coefficients in the full elementary expansion.
We use Mathlib's elementary-symmetric algebra equivalence. The last elementary
variable has index `none` and the other variables have indices `some i`.
-/

namespace OMA.S_arxiv_2611_29860

open MvPolynomial

noncomputable def coordinates (r : ℕ) :
    MvPolynomial (Option (Fin r)) ℤ ≃ₐ[ℤ] symmetricSubalgebra (Fin (r + 1)) ℤ :=
  (renameEquiv ℤ (finSuccEquiv' (Fin.last r)).symm).trans
    (esymmAlgEquiv (Fin (r + 1)) ℤ (by simp))

noncomputable def specializeTop (r : ℕ) :
    MvPolynomial (Option (Fin r)) ℤ →+* MvPolynomial (Fin r) ℤ :=
  (Polynomial.evalRingHom 1).comp (optionEquivLeft ℤ (Fin r)).toRingHom

theorem main :
    ∀ (r n : ℕ) (F : symmetricSubalgebra (Fin (r + 1)) ℤ),
    F.val.IsHomogeneous n →
    (∀ m, 0 ≤ coeff m (specializeTop r ((coordinates r).symm F))) →
    ∀ m, 0 ≤ coeff m ((coordinates r).symm F) := by
  sorry

end OMA.S_arxiv_2611_29860