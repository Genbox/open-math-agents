import Mathlib

/-!
# Stability on fixed-length blocks
Source: https://arxiv.org/abs/2610.21889, Lemma 3.3
Author: Paolo Leonetti
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

Lemma 3.3 is formalized for real sequences whose consecutive differences tend
to zero, with the interval expressed through inequalities on natural indices.
-/

namespace OMA.S_arxiv_2610_21889

theorem main :
    ∀ (x : ℕ → ℝ),
      Filter.Tendsto (fun n => x (n+1) - x n) Filter.atTop (nhds 0) →
      ∀ (η ε : ℝ) (m : ℕ), 0 < ε →
        ∃ N, ∀ n ≥ N, |x n - η| < ε/2 →
          ∀ k, n ≤ k → k ≤ n+m → |x k - η| < ε := by
  sorry

end OMA.S_arxiv_2610_21889