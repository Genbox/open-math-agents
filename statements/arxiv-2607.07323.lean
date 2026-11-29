import Mathlib

/-!
# Lattices and semilattices from rings of characteristic two

Source: https://arxiv.org/abs/2607.07323, Lemma 4.1
Authors: Ivan Chajda, Miroslav Kolárik and Helmut Länger
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

A finite sum of products of two-power monomials is additive in its first
argument over a commutative ring of characteristic two. The paper also
assumes the operation is commutative, which is unnecessary for this equality.
-/
namespace OMA.S_arxiv_2607_07323

theorem main : ∀ (R : Type) [CommRing R] [CharP R 2]
    (I : Finset (ℕ × ℕ)) (a b c : R),
    (∑ p ∈ I, (a+b)^(2^p.1)*c^(2^p.2)) =
      (∑ p ∈ I, a^(2^p.1)*c^(2^p.2)) +
      (∑ p ∈ I, b^(2^p.1)*c^(2^p.2)) := by
  sorry
end OMA.S_arxiv_2607_07323