import Mathlib

/-!
# A linear bound for a modulus of continuity

Source: https://arxiv.org/abs/2611.31830, Lemma 2.2.
Authors: Zihao Wu and Qi Zhang.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The modulus is represented by a real function restricted to nonnegative
arguments. Both inequalities of the lemma are included.
-/

namespace OMA.S_arxiv_2611_31830

theorem main : ∀ (w ν : ℝ → ℝ) (A ρ : ℝ),
    0 < A → 2 * A < ρ →
    ContinuousOn w (Set.Ici 0) → MonotoneOn w (Set.Ici 0) →
    w 0 = 0 → (∀ x, 0 ≤ x → 0 ≤ w x ∧ w x ≤ A * (1 + x)) →
    Monotone ν → (∀ k l, |ν k - ν l| ≤ w |k-l|) →
    (∀ x, 0 ≤ x → w x ≤ ρ*x + w (2*A/ρ)) ∧
    ∀ y₁ y₂ k₁ k₂,
      (y₁-y₂) * (ν k₁-ν k₂) ≤
        (if 0 < (y₁-y₂)*(k₁-k₂) then ρ*(y₁-y₂)*(k₁-k₂) else 0) +
          w (2*A/ρ) * |y₁-y₂| := by
  sorry

end OMA.S_arxiv_2611_31830