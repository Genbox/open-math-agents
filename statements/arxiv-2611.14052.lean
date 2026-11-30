import Mathlib

/-!
# A two-row integer-kernel obstruction

Source: https://arxiv.org/abs/2611.14052, Appendix A, first example.
Authors: Stefan Kuhlmann and Luze Xu.

For the displayed integer kernel vector, every componentwise smaller
nonnegative integer kernel vector is either zero or the whole vector.
Moreover, the vector is not a nonnegative combination of the five displayed
conformal generators with coefficient sum at most one. The enumeration of
all conformal generators is not included in this statement.
-/

namespace OMA.S_arxiv_2611_14052

theorem main :
    (∀ u0 u1 u2 u3 u4 : ℕ,
      u0 ≤ 3 → u1 ≤ 4 → u2 ≤ 1 → u3 ≤ 2 → u4 ≤ 1 →
      u0 + u3 = u2 + 4*u4 → u1 + 3*u4 = 5*u2 + u3 →
      (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0 ∧ u4 = 0) ∨
      (u0 = 3 ∧ u1 = 4 ∧ u2 = 1 ∧ u3 = 2 ∧ u4 = 1)) ∧
    (∀ a b c d e : ℚ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e →
      a + b + c + d + e ≤ 1 →
      ¬ (a + 23*b + c = 3 ∧ 5*a + 6*d + e = 4 ∧
         a + 3*b + d = 1 ∧ 3*c + d + 4*e = 2 ∧ 5*b + c + e = 1)) := by
  sorry

end OMA.S_arxiv_2611_14052