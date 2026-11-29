import Mathlib

/-!
# Bounds for irredundant finite coverings
Elham Mehdi-Nezhad, Isomorphisms and automorphisms of minimal comaximal
hypergraphs of commutative rings, Lemma 2.6(a). An irredundant k-covering
of an n-element set has k ≤ n, and each member has at most n-k+1 elements.
The covering is represented by an indexed family of subsets of Fin n;
irredundancy is expressed using the paper's equivalent private-element
condition from Definition 2.2.

Source: https://arxiv.org/abs/2611.07992, Lemma 2.6(a)
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_07992

theorem main : ∀ n k : ℕ, 2 ≤ k → ∀ C : Fin k → Finset (Fin n),
    (∀ x : Fin n, ∃ i : Fin k, x ∈ C i) →
    (∀ i : Fin k, ∃ p ∈ C i, ∀ j : Fin k, j ≠ i → p ∉ C j) →
    k ≤ n ∧ ∀ i : Fin k, (C i).card ≤ n-k+1 := by sorry

end OMA.S_arxiv_2611_07992