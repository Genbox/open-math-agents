import Mathlib

/-!
# Two nonparallel projections of a finite planar set
Paige Bright and Krystal Taylor, What is... An Exceptional Set Estimate?,
§ A Discrete Model and Sharpness, inequality in the proof of (2).
For two nonparallel projection directions, the size of a finite planar
set is at most the product of the sizes of its two projections. Consequently
the two projection sizes cannot both have squares strictly below |X|. This
is the paper's two-direction estimate, stated with unnormalized directions;
normalizing a nonzero direction does not change its fibers.

Source: https://arxiv.org/abs/2611.18250
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

open scoped Classical
namespace OMA.S_arxiv_2611_18250

def projection (a b : ℝ) (x : ℝ × ℝ) : ℝ := a*x.1+b*x.2

theorem main : ∀ (X : Finset (ℝ × ℝ)) (a b c d : ℝ), a*d-b*c ≠ 0 →
    let P := X.image (projection a b)
    let Q := X.image (projection c d)
    X.card ≤ P.card * Q.card ∧ ¬ (P.card^2 < X.card ∧ Q.card^2 < X.card) := by sorry

end OMA.S_arxiv_2611_18250