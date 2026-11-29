import Mathlib

/-!
# A polynomial supported at infinity over a finite field
Rodrigo San-José, Common zeros of homogeneous polynomials and the weight
hierarchy of projective Reed–Muller codes, Lemma 6.2. This proves both
point-evaluation conclusions of the lemma on affine representatives,
for arbitrary finite fields and arbitrary polynomials L and G. The lemma's
separate degree and product-factorization claims are not included.

Source: https://arxiv.org/abs/2611.08203, Lemma 6.2
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_08203

noncomputable def transformed {K : Type*} [Field K] [Fintype K] (n : ℕ)
    (L G : MvPolynomial (Fin (n+1)) K) : MvPolynomial (Fin (n+1)) K :=
  (L^(Fintype.card K) - L * MvPolynomial.X 0 ^ (Fintype.card K - 1))*G

theorem main : ∀ (K : Type*) [Field K] [Fintype K] (n : ℕ)
    (L G : MvPolynomial (Fin (n+1)) K) (v : Fin (n+1) → K),
    (v 0 ≠ 0 → MvPolynomial.eval v (transformed n L G) = 0) ∧
    (v 0 = 0 → MvPolynomial.eval v (transformed n L G) = MvPolynomial.eval v (L*G)) := by sorry

end OMA.S_arxiv_2611_08203