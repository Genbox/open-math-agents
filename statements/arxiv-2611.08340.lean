import Mathlib

/-!
# Finite generation makes S-torsion uniform
Ahmed Hamed, Hwankoo Kim, and Malik Tusif Ahmed, Almost S-GCD domains:
localization, class groups, and extensions, Proposition 2.7 (final
assertion). For a finitely generated module, elementwise S-torsion is
uniform S-torsion. A finite spanning set is given explicitly; the result
holds over every commutative ring, without the domain hypothesis.

Source: https://arxiv.org/abs/2611.08340, Proposition 2.7
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_08340

theorem main : ∀ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) (F : Finset M), Submodule.span R (F : Set M) = ⊤ →
    ((∀ x : M, ∃ s : S, (s : R) • x = 0) ↔ ∃ s : S, ∀ x : M, (s : R) • x = 0) := by sorry

end OMA.S_arxiv_2611_08340