import Mathlib

/-!
# A two-dimensional ordered algebra example
Source: https://arxiv.org/abs/2611.28696, Example 3.21
Authors: Bahri Turan, Hüma Gürkök
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the example's associative, commutative, positive product,
its preservation of coordinatewise joins by positive multipliers, and the
explicit failure of the stated disjointness property.
-/

namespace OMA.S_arxiv_2611_28696

def prod (a b : ℝ × ℝ) : ℝ × ℝ := (a.1*b.1, a.1*b.1)

theorem main :
    (∀ a b c, prod (prod a b) c = prod a (prod b c)) ∧
    (∀ a b, prod a b = prod b a) ∧
    (∀ a b, 0 ≤ a.1 → 0 ≤ a.2 → 0 ≤ b.1 → 0 ≤ b.2 →
      0 ≤ (prod a b).1 ∧ 0 ≤ (prod a b).2) ∧
    (∀ c a b, 0 ≤ c.1 → prod c (a ⊔ b) = prod c a ⊔ prod c b) ∧
    (((1,0) : ℝ × ℝ) ⊓ (0,1) = 0 ∧ prod (1,0) (1,0) ⊓ (0,1) = (0,1)) := by
  sorry

end OMA.S_arxiv_2611_28696