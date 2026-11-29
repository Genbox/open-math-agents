import Mathlib

/-!
# D(u²)-triples and quadruples of triangular numbers

Source: https://arxiv.org/abs/2609.28018, Lemma 2.1
Author: Pavao Radić.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the recurrence y₀=1, y₁=8u+U, y_(k+2)=2U y_(k+1)-y_k,
where U=2n+1, the quadratic expression y_(k+1)²-2U y_k y_(k+1)+y_k²
is the constant 4(16u²-n(n+1)). This holds for all integer parameters,
including the paper's positive u and n ∈ {4u-1,4u}.
-/
namespace OMA.S_arxiv_2609_28018

def pellSeq (u n : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 8*u+(2*n+1)
  | k+2 => 2*(2*n+1)*pellSeq u n (k+1)-pellSeq u n k

theorem main : ∀ (u n : ℤ) (k : ℕ),
    (pellSeq u n (k+1))^2 - 2*(2*n+1)*pellSeq u n k*pellSeq u n (k+1) +
      (pellSeq u n k)^2 = 4*(16*u^2-n*(n+1)) := by
  sorry
end OMA.S_arxiv_2609_28018