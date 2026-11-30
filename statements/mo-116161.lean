import Mathlib
/-! # A nonzero kernel solution for the quadratic system
When the k×l matrix G has more columns than rows, it has a nonzero kernel
vector y. For any choice of the dᵢ rows and any H, the system in the question
then vanishes. This treats the case where the matrices and y share a field
(in particular, a finite field with extension degree one).
Source: https://mathoverflow.net/questions/116161
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
open Matrix
namespace OMA.S_mo_116161
theorem main : ∀ (K : Type) [Field K] (k l m s : ℕ)
  (G : Matrix (Fin k) (Fin l) K) (D : Matrix (Fin m) (Fin k) K)
  (H : Matrix (Fin s) (Fin m) K), k < l →
  ∃ y : Fin l → K, y ≠ 0 ∧ H *ᵥ (D *ᵥ (G *ᵥ y)) = 0 := by sorry
end OMA.S_mo_116161