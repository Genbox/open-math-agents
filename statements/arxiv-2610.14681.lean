import Mathlib

/-!
# Pairwise Compatibility Graphs of Unweighted Caterpillars

Source: https://arxiv.org/abs/2610.14681, Lemma 2.
Authors: Cyriac Antony, Manuel Lafond, Angelo Monti, and Blerina Sinaimeri.

For an interval-difference labeling, if x is adjacent to u and w and the label of v lies strictly between their labels, while the label of x lies outside that interval, then x is adjacent to v. Integer labels are allowed, and only the distinctness needed for the conclusion is assumed.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_14681

def DifferenceLabel {V : Type} (G : SimpleGraph V) (a b : ℤ) (p : V → ℤ) : Prop :=
  ∀ x y, x ≠ y → (G.Adj x y ↔ a ≤ |p x - p y| ∧ |p x - p y| ≤ b)

theorem main : ∀ (V : Type) (G : SimpleGraph V) (a b : ℤ) (p : V → ℤ)
    (x u v w : V), DifferenceLabel G a b p → x ≠ v → G.Adj x u → G.Adj x w →
    (p x ≤ p u ∧ p u < p v ∧ p v < p w ∨
     p u < p v ∧ p v < p w ∧ p w ≤ p x) → G.Adj x v := by
  sorry

end OMA.S_arxiv_2610_14681