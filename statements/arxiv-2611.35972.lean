import Mathlib

/-!
# Anchored conflict-free colorings
Source: https://arxiv.org/abs/2611.35972, proof of Lemma 3.1
Authors: Suchanda Roy, Ramesh Hariharasubramanian, Tithi Dwary, Biswajit Das
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the anchor construction used in the lemma: a fresh color at
an anchor extends the conflict-free coloring, while preserving a second
singleton color. The algorithmic and logarithmic bounds are not asserted here.
-/

namespace OMA.S_arxiv_2611_35972

def HasUniqueColor {X : Type} (c : X → ℕ) (s : Finset X) : Prop :=
  ∃ x ∈ s, c x ≠ 0 ∧ ∀ y ∈ s, c y = c x → y = x

theorem main :
    ∀ {X : Type} [DecidableEq X] (F : Finset (Finset X))
      (c : X → ℕ) (p q : X) (fresh : ℕ),
      q ≠ p → fresh ≠ 0 → c q ≠ 0 →
      (∀ x, x ≠ p → c x ≠ fresh) →
      (∀ x, x ≠ p → c x = c q → x = q) →
      (∀ s ∈ F, p ∉ s → HasUniqueColor c s) →
      let C : X → ℕ := fun x => if x = p then fresh else c x
      (∀ s ∈ F, HasUniqueColor C s) ∧
      C p ≠ C q ∧ (∀ x, C x = C p → x = p) ∧
      (∀ x, C x = C q → x = q) := by
  sorry

end OMA.S_arxiv_2611_35972