import Mathlib

/-!
# Pseudo-Frobenius numbers of an intersection
W. G. Hernández-Yanes and J. C. Rosales, The covariety of numerical
semigroups with some prescribed pseudo-Frobenius numbers, Lemma 2.3.
If f is a pseudo-Frobenius number of both numerical semigroups S and T,
then f is a pseudo-Frobenius number of their intersection. Numerical
semigroups are represented as additive submonoids of ℤ containing only
nonnegative integers and with finite complement in ℕ; this permits f = -1
for the semigroup ℕ, as in the paper.

Source: https://arxiv.org/abs/2611.09425, Lemma 2.3
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_09425

def numerical (S : AddSubmonoid ℤ) : Prop :=
  (∀ s ∈ S, 0 ≤ s) ∧ {n : ℕ | (n : ℤ) ∉ S}.Finite

def pseudoFrobenius (S : AddSubmonoid ℤ) (f : ℤ) : Prop :=
  f ∉ S ∧ ∀ s ∈ S, s ≠ 0 → f+s ∈ S

theorem main : ∀ S T : AddSubmonoid ℤ, numerical S → numerical T → ∀ f : ℤ,
    pseudoFrobenius S f → pseudoFrobenius T f → pseudoFrobenius (S ⊓ T) f := by sorry

end OMA.S_arxiv_2611_09425