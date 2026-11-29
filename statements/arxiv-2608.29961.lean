import Mathlib

/-!
# Congruence-simple multiplicatively idempotent semirings

Source: https://arxiv.org/abs/2608.29961, Lemma 3.4
Author: Damian Siejwa.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

In a semiring whose multiplicative semigroup is a regular band, the map
x ↦ r x r preserves addition and multiplication for each r. A regular band
is encoded by x²=x and xyzx=xyxzx; no multiplicative identity is assumed.
Here the semiring is additionally assumed to have a zero element.
-/
namespace OMA.S_arxiv_2608_29961

theorem main : ∀ (R : Type) [NonUnitalSemiring R],
    (∀ x : R, x*x = x) →
    (∀ x y z : R, x*y*z*x = x*y*x*z*x) →
    ∀ r x y : R, r*(x+y)*r = r*x*r + r*y*r ∧
      r*(x*y)*r = (r*x*r)*(r*y*r) := by
  sorry
end OMA.S_arxiv_2608_29961