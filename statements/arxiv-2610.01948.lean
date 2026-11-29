import Mathlib

/-!
# Invertibility of structured perturbations of singular matrices

Source: https://arxiv.org/abs/2610.01948, Lemma 2.3
Author: Johan Öinert.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For rectangular matrices U and V over a commutative ring, the two square
matrices I+UV and I+VU are simultaneously invertible and have equal
determinants. This covers all of part (b) and the commutative-ring case of
part (a); the paper also proves part (a) for noncommutative rings.
-/
namespace OMA.S_arxiv_2610_01948

theorem main : ∀ (R : Type) [CommRing R] (n k : ℕ)
    (U : Matrix (Fin n) (Fin k) R) (V : Matrix (Fin k) (Fin n) R),
    (IsUnit (1 + U*V) ↔ IsUnit (1 + V*U)) ∧
    Matrix.det (1 + U*V) = Matrix.det (1 + V*U) := by
  sorry
end OMA.S_arxiv_2610_01948