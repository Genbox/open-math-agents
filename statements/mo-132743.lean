import Mathlib

/-!
# The one-sparse vector case

For one-sparse vectors, the span of the previously occupied coordinate axes
contains a new nonzero one-sparse vector exactly when its coordinate was
already occupied. If the old supports form S, there are N-|S| available new
coordinates. This is the deterministic counting part of the m=1 case; the
probability-space construction is not formalized.

Source: https://mathoverflow.net/questions/132743
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_132743

theorem main : ∀ (F : Type) [Field F] (N : ℕ) (S : Finset (Fin N))
  (i : Fin N) (c : F), c ≠ 0 →
  (Pi.single i c ∈ Submodule.span F {v : Fin N → F | ∃ j ∈ S, v = Pi.single j 1} ↔ i ∈ S) ∧
  ((Finset.univ : Finset (Fin N)) \ S).card + S.card = N := by sorry

end OMA.S_mo_132743