import Mathlib

/-!
# Frobenius Numbers Associated with Primitive Pythagorean Quadruples

Source: https://arxiv.org/abs/2609.21397, Lemma 2.3.
Authors: WonTae Hwang and Kyunghwan Song.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The paper's inequality mB > (m-1)C, with B=m²-Q and C=m²+Q,
holds for every positive Q and m ≥ 2Q. The paper takes Q=n²+p².
-/
namespace OMA.S_arxiv_2609_21397

theorem main : ∀ m q : ℤ, 0 < q → 2*q ≤ m →
    (m-1)*(m^2+q) < m*(m^2-q) := by
  sorry
end OMA.S_arxiv_2609_21397