import Mathlib

/-!
# Neighbourly codes: the cube bound, doubling and the 3/4 construction

Source: https://arxiv.org/abs/2611.35194, Section 2 (Definition 2.1, the volume bound
M_k <= 2^k, the doubling step M_{k+1} >= 2 M_k and the codes G_k with 3 * 2^(k-2) words)
of "More than 2^d neighbourly simplices in R^d".

A word of length n is a function `Fin n → Option Bool` (`none` is the star, `some false` and
`some true` are the bits 0 and 1). Its support is the set of positions that are not stars and
its weight is the size of the support. Two words conflict at a position when both have a bit
there and the bits differ. A neighbourly k-code is a finite set of words of weight k such that
any two distinct words conflict at exactly one position and distinct words have distinct
supports (Definition 2.1).

The statement has three parts, all taken from Section 2 of the paper:
1. for every k >= 2 there is a neighbourly k-code with exactly 3 * 2^(k-2) words (the codes G_k,
   obtained by repeated doubling of T = {00*, 1*0, *11});
2. every neighbourly k-code has at most 2^k words (the cylinders of its words are pairwise
   disjoint subsets of the cube {0,1}^n, each of relative volume 2^(-k));
3. the doubling step: from a neighbourly k-code with k >= 1 one gets a neighbourly
   (k+1)-code with twice as many words (so M_{k+1} >= 2 M_k).
Not covered: the paper's main results (the construction of 18 neighbourly 4-simplices, the
upper bounds M_k < 35/46 * 2^k, M_k = 3 * 2^(k-2) for k <= 8).
-/

namespace OMA.S_arxiv_2611_35194

/-- Two letters of `{0, 1, ⋆}` conflict when both are bits and they differ. -/
def Conflict (a b : Option Bool) : Prop := ∃ x y : Bool, a = some x ∧ b = some y ∧ x ≠ y

/-- The support of a word: the positions that are not stars. -/
def supp {n : ℕ} (w : Fin n → Option Bool) : Set (Fin n) := {i | w i ≠ none}

/-- A neighbourly k-code (Definition 2.1): every word has weight k, any two distinct words
conflict at exactly one position, and distinct words have distinct supports. -/
def IsNeighbourlyCode {n : ℕ} (k : ℕ) (V : Finset (Fin n → Option Bool)) : Prop :=
  (∀ w ∈ V, Nat.card {i : Fin n // w i ≠ none} = k) ∧
  (∀ u ∈ V, ∀ v ∈ V, u ≠ v → Nat.card {i : Fin n // Conflict (u i) (v i)} = 1) ∧
  (∀ u ∈ V, ∀ v ∈ V, u ≠ v → supp u ≠ supp v)

theorem main :
    (∀ k : ℕ, 2 ≤ k → ∃ (n : ℕ) (V : Finset (Fin n → Option Bool)),
        IsNeighbourlyCode k V ∧ V.card = 3 * 2 ^ (k - 2)) ∧
    (∀ (k n : ℕ) (V : Finset (Fin n → Option Bool)), IsNeighbourlyCode k V → V.card ≤ 2 ^ k) ∧
    (∀ (k n : ℕ) (V : Finset (Fin n → Option Bool)), 1 ≤ k → IsNeighbourlyCode k V →
        ∃ (m : ℕ) (W : Finset (Fin m → Option Bool)),
          IsNeighbourlyCode (k + 1) W ∧ W.card = 2 * V.card) := by
  sorry

end OMA.S_arxiv_2611_35194
