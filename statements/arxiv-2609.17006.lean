import Mathlib

/-!
# Unipotence of a double commutator with transvections

Source: https://arxiv.org/abs/2609.17006, Lemma 2.2(i)-(ii)
Author: Ihechukwu Chinyere
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The product of rank-one operators u ⊗ f and v ⊗ g is f(v) times
u ⊗ g. The square identity follows as the special case v=u, g=f.
The identities hold for arbitrary modules over commutative rings.
-/
namespace OMA.S_arxiv_2609_17006

theorem main : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (u v : M) (f g : M →ₗ[R] R),
    (f.smulRight u).comp (g.smulRight v) = f v • (g.smulRight u) ∧
    (f.smulRight u).comp (f.smulRight u) = f u • (f.smulRight u) := by
  sorry
end OMA.S_arxiv_2609_17006