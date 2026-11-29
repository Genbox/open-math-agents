import Mathlib

/-!
# Neighborhoods in weighted type-graph blowups
Elham Mehdi-Nezhad, Domination and maximal intersecting families in
comaximal graphs of commutative rings, Lemma 2.5(i).
For k ≥ 2, the type graph has the nonempty proper subsets of Fin k as
vertices, adjacent exactly when disjoint. Each type A is blown up into a
nonempty class of w(A) vertices. Two vertices have the same neighborhood
if and only if they belong to the same class.

Source: https://arxiv.org/abs/2611.08022, Lemma 2.5(i)
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_08022

abbrev TypeVertex (k : ℕ) := {A : Finset (Fin k) // A.Nonempty ∧ A ≠ Finset.univ}
abbrev Blowup (k : ℕ) (w : TypeVertex k → ℕ) := Σ A : TypeVertex k, Fin (w A)
def adjacent {k : ℕ} {w : TypeVertex k → ℕ} (x y : Blowup k w) : Prop :=
  Disjoint x.1.1 y.1.1

theorem main : ∀ (k : ℕ), 2 ≤ k → ∀ (w : TypeVertex k → ℕ),
    (∀ A, 0 < w A) → ∀ x y : Blowup k w,
      (∀ z : Blowup k w, adjacent x z ↔ adjacent y z) ↔ x.1 = y.1 := by sorry

end OMA.S_arxiv_2611_08022