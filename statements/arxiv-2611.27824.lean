import Mathlib

/-!
# Rescaling shift-algebra structure constants
Susan J. Sierra and James Timmins, Lemma 3.2, give an isomorphism to the shift Lie algebra by
rescaling Eᵢ with the product of the preceding structure constants. This
formalizes the bracket identities and nonvanishing of those scaling factors
in that construction, with indices starting at zero. The existence of a
basis and the resulting isomorphism are not asserted here.

Source: https://arxiv.org/abs/2611.27824, Lemma 3.2
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_27824

theorem main : ∀ (K : Type*) [Field K] (L : Type*) [LieRing L] [LieAlgebra K L]
    (H : L) (E : ℕ → L) (lam : ℕ → K),
    (∀ i, ⁅H,E i⁆ = lam i • E (i+1)) → (∀ i j, ⁅E i,E j⁆ = 0) →
    (∀ i, ⁅H,(∏ k ∈ Finset.range i, lam k) • E i⁆ =
      (∏ k ∈ Finset.range (i+1), lam k) • E (i+1)) ∧
    (∀ i j, ⁅(∏ k ∈ Finset.range i, lam k) • E i,
      (∏ k ∈ Finset.range j, lam k) • E j⁆ = 0) ∧
    ((∀ i, lam i ≠ 0) → ∀ i, (∏ k ∈ Finset.range i, lam k) ≠ 0) := by sorry

end OMA.S_arxiv_2611_27824