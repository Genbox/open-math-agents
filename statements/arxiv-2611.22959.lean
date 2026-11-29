import Mathlib

/-!
# Adjoining a point outside a triple product
Mikhail Kabenyuk, Lemma 5: adjoining a point outside C C⁻¹ C preserves
any nonempty left or right translate intersection; an empty intersection
can gain only the two indicated points. The proof works for arbitrary subsets.
Source: https://arxiv.org/abs/2611.22959, Lemma 5
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_arxiv_2611_22959

def leftHit {G : Type*} [Group G] (C : Set G) (h t : G) : Prop :=
  ∃ c ∈ C, h*c=t ∧ t ∈ C

def rightHit {G : Type*} [Group G] (C : Set G) (h t : G) : Prop :=
  ∃ c ∈ C, c*h=t ∧ t ∈ C

theorem main : ∀ (G : Type*) [Group G] (C : Set G) (z h : G),
    (∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, z ≠ a*b⁻¹*c) → h ≠ 1 →
    ( (∃ t, leftHit C h t) → ∀ t, leftHit (C ∪ {z}) h t ↔ leftHit C h t) ∧
    ( (¬ ∃ t, leftHit C h t) → ∀ t, leftHit (C ∪ {z}) h t → t=z ∨ t=h*z) ∧
    ( (∃ t, rightHit C h t) → ∀ t, rightHit (C ∪ {z}) h t ↔ rightHit C h t) ∧
    ( (¬ ∃ t, rightHit C h t) → ∀ t, rightHit (C ∪ {z}) h t → t=z ∨ t=z*h) := by sorry
end OMA.S_arxiv_2611_22959