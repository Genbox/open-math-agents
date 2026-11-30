import Mathlib

namespace OMA.S_mo_26719

/-- https://mathoverflow.net/questions/26719
A one-parameter family of unit equilateral triangles whose vertices lie on three
congruent circles. This gives examples for the first part of the question; it
does not address the additional noncongruent, nonconcentric case.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    ∃ f : Set.Ioo (-1 : ℝ) 1 → Fin 3 → ℝ × ℝ,
      Function.Injective f ∧
      ∀ t, (f t 0).1 ^ 2 + (f t 0).2 ^ 2 = 1 ∧
        ((f t 1).1 - 1) ^ 2 + (f t 1).2 ^ 2 = 1 ∧
        ((f t 2).1 - 1 / 2) ^ 2 + ((f t 2).2 - Real.sqrt 3 / 2) ^ 2 = 1 ∧
        ((f t 0).1 - (f t 1).1) ^ 2 + ((f t 0).2 - (f t 1).2) ^ 2 = 1 ∧
        ((f t 0).1 - (f t 2).1) ^ 2 + ((f t 0).2 - (f t 2).2) ^ 2 = 1 ∧
        ((f t 1).1 - (f t 2).1) ^ 2 + ((f t 1).2 - (f t 2).2) ^ 2 = 1 := by
  sorry

end OMA.S_mo_26719