import Mathlib

/-!
Pythagorean identity for the Hermitian and skew-Hermitian parts of a unitary matrix.

Source: https://arxiv.org/abs/2611.32179 (Seung-Yeal Ha, Chaejoo Lee, Eunjun Lee, Jaemoon Lee,
Seung-Yeon Ryoo, "Relaxation dynamics of Winfree oscillators on Riemannian manifolds"), Lemma 4.2.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Lemma 4.2 of the paper (used for the Winfree matrix model on `U(d)`): for a unitary matrix `U`
with Hermitian part `H = (U + U*)/2` and skew-Hermitian part `K = (U - U*)/2`, every vector
`x ∈ C^d` satisfies `‖x‖^2 = ‖H x‖^2 + ‖K x‖^2`.

Formalized: exactly this statement for every dimension `d` and unitary `U ∈ U(d)`, with `‖·‖` the
Euclidean norm on `C^d` (`EuclideanSpace ℂ (Fin d)`), together with the structural facts that
`H` is Hermitian, `K` is skew-Hermitian and `H + K = U`. Not covered: the rest of the paper.
-/

namespace OMA.S_arxiv_2611_32179

/-- Hermitian part `(U + U*)/2`. -/
noncomputable def hermPart {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℂ) • (U + U.conjTranspose)

/-- Skew-Hermitian part `(U - U*)/2`. -/
noncomputable def skewPart {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (1 / 2 : ℂ) • (U - U.conjTranspose)

theorem main : ∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ), U ∈ Matrix.unitaryGroup (Fin d) ℂ →
    (hermPart U).conjTranspose = hermPart U ∧
    (skewPart U).conjTranspose = -skewPart U ∧
    hermPart U + skewPart U = U ∧
    ∀ x : EuclideanSpace ℂ (Fin d),
      ‖x‖ ^ 2 = ‖Matrix.toEuclideanLin (hermPart U) x‖ ^ 2 +
        ‖Matrix.toEuclideanLin (skewPart U) x‖ ^ 2 := by
  sorry

end OMA.S_arxiv_2611_32179
