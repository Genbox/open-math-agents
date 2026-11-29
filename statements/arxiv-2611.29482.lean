import Mathlib

/-!
# Nonvanishing of a squared difference on a free group-algebra module

Source: https://arxiv.org/abs/2611.29482, Lemma 2.4(iii).
Author: M. Yasir Kızmaz.

For an odd prime p and a finite p-group L, each nonidentity element g
acts on a nonzero free module over the group algebra of L over the
field with p elements so that the square of g minus the identity
is a nonzero operator.
-/

namespace OMA.S_arxiv_2611_29482

theorem main : ∀ (p : ℕ) (L : Type) [Group L] [Finite L]
    (M : Type) [AddCommGroup M] [Module (MonoidAlgebra (ZMod p) L) M]
    [Module.Free (MonoidAlgebra (ZMod p) L) M] [Nontrivial M],
    p.Prime → Odd p → IsPGroup p L →
    ∀ g : L, g ≠ 1 → ∃ v : M, ((MonoidAlgebra.of (ZMod p) L g - 1) ^ 2) • v ≠ 0 := by
  sorry

end OMA.S_arxiv_2611_29482