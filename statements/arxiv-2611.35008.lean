import Mathlib

/-!
# Midpoints on a sphere
Source: https://arxiv.org/abs/2611.35008, proof of Lemma 2.2
Author: Samuel Korsky
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the geometric assertion used in the proof: three points on a
sphere whose middle point is their midpoint must coincide. The arithmetic
colouring and labelling construction is not asserted here.
-/

namespace OMA.S_arxiv_2611_35008

theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (u v w : E), ‖u‖ = ‖v‖ → ‖w‖ = ‖v‖ →
      u + w = (2 : ℝ) • v → u = v ∧ w = v := by
  sorry

end OMA.S_arxiv_2611_35008