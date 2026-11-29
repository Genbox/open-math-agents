import Mathlib

/-!
# Tensor product of a divisible module with a torsion module
Oisín Flynn-Connolly, Henning Basold, and Chase Ford, Final coalgebras over
R-modules, Proposition 1. Over a domain, the tensor product of a divisible
module and a torsion module is zero. Divisibility and torsion are expressed
by the elementwise conditions in the paper.

Source: https://arxiv.org/abs/2611.03174, Proposition 1
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

open scoped TensorProduct

namespace OMA.S_arxiv_2611_03174

theorem main : ∀ (R M T : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T],
    (∀ (m : M) (r : R), r ≠ 0 → ∃ y : M, m = r • y) →
    (∀ t : T, ∃ r : R, r ≠ 0 ∧ r • t = 0) →
    ∀ z : M ⊗[R] T, z = 0 := by sorry

end OMA.S_arxiv_2611_03174