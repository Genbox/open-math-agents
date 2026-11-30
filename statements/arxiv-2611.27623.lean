import Mathlib

/-!
# Exact cardinality under quadratic penalties

Source: https://arxiv.org/abs/2611.27623, Theorem 2.1 and Corollary 2.1.
Authors: Roman Kuzel, Mátyás Koniorczyk, and Janez Povh.

Suppose the optimal objective at each cardinality has lower and upper slope
bounds around a target cardinality. If the linear and positive quadratic
penalties strictly exceed the corresponding thresholds, every different
cardinality has strictly greater penalized objective. The formulation is
given directly in terms of cardinality-indexed minima.
-/

namespace OMA.S_arxiv_2611_27623

theorem main : ∀ (q : ℕ → ℝ) (k : ℕ) (A B lam μ : ℝ),
    0 < μ → A < lam + μ → lam - μ < B →
    (∀ l, l < k → q k - q l ≤ A * ((k : ℝ) - l)) →
    (∀ l, k < l → B * ((l : ℝ) - k) ≤ q l - q k) →
    ∀ l, l ≠ k →
      q k < q l - lam * ((l : ℝ) - k) + μ * ((l : ℝ) - k) ^ 2 := by
  sorry

end OMA.S_arxiv_2611_27623