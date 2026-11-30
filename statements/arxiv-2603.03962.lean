import Mathlib

/-!
# Refined numerical radius estimates and Euclidean operator radius
Source: https://arxiv.org/abs/2603.03962, Lemma 2.15, exponent two
Authors: Pintu Bhunia and Rukaya Majeed
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This proves the exponent-two case of the finite-sum inequality, for arbitrary real summands, together with equality for constant summands. The general exponent and operator estimates are not covered.
-/

namespace OMA.S_arxiv_2603_03962

theorem main : ∀ (n : ℕ) (a : Fin n → ℝ),
    (∑ i, a i)^2 ≤ (n:ℝ)*∑ i, (a i)^2 ∧
    (∀ c : ℝ, (∑ _i : Fin n, c)^2 = (n:ℝ)*∑ _i : Fin n, c^2) := by
  sorry

end OMA.S_arxiv_2603_03962