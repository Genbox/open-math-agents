import Mathlib

/-!
# Height constraints for antichains

Source: https://arxiv.org/abs/2611.30371, Proposition 3.1.
Andrew Elvey Price and Minjae Park characterize coordinatewise strict
antichains by height differences and the largest negative floor displacement.
The heights here are rescaled so the diagonal direction is the all-ones vector;
the equivalence also holds without requiring floor vectors to sum to zero.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_30371

/-- Largest negative coordinate of a displacement. -/
noncomputable def heightBound (d : ℕ) (hd : 0 < d) (u : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i => -u i)

theorem main : ∀ (d r : ℕ) (hd : 0 < d) (f : Fin r → Fin d → ℝ)
    (h : Fin r → ℝ),
    (∀ k l, ¬ ∀ i, f k i + h k < f l i + h l) ↔
    ∀ k l, h k - h l ≤ heightBound d hd (fun i => f k i - f l i) := by
  sorry

end OMA.S_arxiv_2611_30371