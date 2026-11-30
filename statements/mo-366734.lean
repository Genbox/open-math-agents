import Mathlib

/-!
# The one-dimensional simplex case

For the 1-simplex [0,1], every continuous map fixing the two endpoint faces
must take the value 1/2 at an interior point. Thus no such map can have image
contained in the boundary {0,1}. This proves the dimension-one instance of
the question, not its higher-dimensional assertion.

Source: https://mathoverflow.net/questions/366734
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_366734

theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
    f 0 = 0 → f 1 = 1 →
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, f x = 1/2 := by sorry

end OMA.S_mo_366734