import Mathlib

/-!
# D(N)-quadruples in upper-triangular 2 × 2 integer matrices

Source: https://arxiv.org/abs/2608.29968, Lemma 3.
Authors: Andrej Dujella and Zrinka Franušić.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The degenerate construction has the Jordan D(N) property. The four
distinct pair types are written with both sides doubled, so that the
symmetrized product needs no division; this includes the 2×2 integer
matrix case of the paper and works in any associative ring.
-/
namespace OMA.S_arxiv_2608_29968

theorem main : ∀ {R : Type*} [Ring R] (a k : R),
    let n := k^2-a^2
    let b := 2*a+2*k
    let c := 5*a+4*k
    (2*n + (a*a+a*a) = 2*k^2) ∧
    (2*n + (a*b+b*a) = 2*(a+k)^2) ∧
    (2*n + (a*c+c*a) = 2*(2*a+k)^2) ∧
    (2*n + (b*c+c*b) = 2*(3*a+3*k)^2) := by
  sorry
end OMA.S_arxiv_2608_29968
