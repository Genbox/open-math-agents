import Mathlib

/-!
# Universal shift congruences for weighted permutation sequences

Source: https://arxiv.org/abs/2610.15849, Lemma 22
Author: Ahaan Kallat.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For falling factorials, shifting the top argument by k preserves residues
modulo k through order n; for n < r ≤ n+k the shifted falling factorial is
divisible by k. The paper writes (x)ᵣ for Nat.descFactorial x r.
-/
namespace OMA.S_arxiv_2610_15849

theorem main : ∀ n k r : ℕ, 1 ≤ k →
    (r ≤ n → Nat.ModEq k ((n+k).descFactorial r) (n.descFactorial r)) ∧
    (n < r → r ≤ n+k → k ∣ (n+k).descFactorial r) := by
  sorry
end OMA.S_arxiv_2610_15849