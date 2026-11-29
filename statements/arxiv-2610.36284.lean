import Mathlib

/-!
# Retriangular numbers and affine maps between polygonal numbers

Source: https://arxiv.org/abs/2610.36284, Proposition 7.2, first equivalence
Author: Mateo Matijasevick.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The set of affine self-maps of a subset S of ℝ is closed under pointwise
addition if and only if S is closed under addition. The later near-semiring
claims in Proposition 7.2 are not included.
-/
namespace OMA.S_arxiv_2610_36284

def affineSelf (S : Set ℝ) (a b : ℝ) : Prop := ∀ x ∈ S, a*x+b ∈ S

theorem main : ∀ S : Set ℝ,
    (∀ a b c d : ℝ, affineSelf S a b → affineSelf S c d → affineSelf S (a+c) (b+d)) ↔
    (∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) := by
  sorry
end OMA.S_arxiv_2610_36284