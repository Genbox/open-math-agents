import Mathlib

/-!
# A nontrivial quadratic perturbation of the identity that is injective

Source: https://arxiv.org/abs/2611.09629, Theorem 6, Ruikai Chen.

On any finite-dimensional vector space of dimension greater than one
over a field of characteristic different from two, there is a nonzero
quadratic map whose sum with the identity is injective.
-/

namespace OMA.S_arxiv_2611_09629

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V],
    (2 : K) ≠ 0 → 1 < Module.finrank K V →
    ∃ Q : QuadraticMap K V V, Q ≠ 0 ∧ Function.Injective (fun v => Q v + v) := by
  sorry

end OMA.S_arxiv_2611_09629