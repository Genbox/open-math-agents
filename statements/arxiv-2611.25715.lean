import Mathlib

open scoped Matrix

/-!
# Determinants of bordered principal minors

Source: https://arxiv.org/abs/2611.25715, Lemma 3, determinant assertions,
by Qingying Deng and Chaoyang Zhang.

For an odd-sized principal block, attach the border before taking its
determinant. For an even-sized block, omit the border. The result equals
the corresponding binary principal determinant for a detector, and
every odd-sized principal minor of the full bordered matrix is zero.
-/

namespace OMA.S_arxiv_2611_25715

def rankOne {I : Type} (t : I → ℝ) : Matrix I I ℝ :=
  fun i j => t i * t j

def border {I : Type} (K : Matrix I I ℝ) (t : I → ℝ) :
    Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ :=
  Matrix.fromBlocks K (fun i _ => t i) (fun _ j => -t j) 0

def principal {I R : Type} (M : Matrix I I R) (S : Finset I) : Matrix S S R :=
  M.submatrix Subtype.val Subtype.val

noncomputable def parityMinor {I : Type} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (t : I → ℝ) : ℝ :=
  if Odd (Fintype.card I) then (border K t).det else K.det

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2))
      (K : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ),
      Kᵀ = -K →
      (∀ S : Finset (Fin n), (principal (K + rankOne t) S).det = ((principal A S).det.val : ℝ)) →
      (∀ S : Finset (Fin n),
        parityMinor (principal K S) (fun i : S => t i) = ((principal A S).det.val : ℝ)) ∧
      (∀ T : Finset (Fin n ⊕ Unit), Odd T.card → (principal (border K t) T).det = 0) := by
  sorry

end OMA.S_arxiv_2611_25715