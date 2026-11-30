import Mathlib

/-!
# Algebraically orthogonal positive elements have trivial order-interval intersection

Source: https://arxiv.org/abs/2611.31425, Proposition 3.1
(J. Jokela, "Disjointness, Orthogonality and Commutativity in C*-Algebras", 2026)
Credit: @Genbox

Proposition 3.1 of the paper: if `A` is a C*-algebra and `a, b ∈ A⁺` satisfy `a * b = 0`,
then the order intervals satisfy `[0, a] ∩ [0, b] = {0}`. In Lean, `A` is a (possibly
non-unital) C*-algebra (`CStarAlgebra`) with its usual order (`PartialOrder` and
`StarOrderedRing`, i.e. `x ≥ 0` iff `x` is a sum of elements `y⋆ y`), and the intervals are
`Set.Icc 0 a` and `Set.Icc 0 b`. The paper's `A` need not be unital; here `CStarAlgebra` is
the unital version in Mathlib, which is the only part of the statement not covered
(non-unital algebras reduce to this case by unitization).
-/

namespace OMA.S_arxiv_2611_31425

/-- Proposition 3.1 of arXiv:2611.31425. -/
theorem main : ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a b : A), 0 ≤ a → 0 ≤ b → a * b = 0 → Set.Icc (0 : A) a ∩ Set.Icc 0 b = {0} := by
  sorry

end OMA.S_arxiv_2611_31425
