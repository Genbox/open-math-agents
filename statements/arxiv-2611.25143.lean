import Mathlib

/-!
# New lower bounds for six small hypergraph Ramsey numbers

Source: https://arxiv.org/abs/2611.25143, Lemma 12.
Author: Christian Lysenstøen.

If a group acting on a set contains a subgroup that preserves a set of t+1 points and acts transitively on those points, every invariant coloring gives all t-subsets of that set the same color. Consequently no invariant two-coloring avoids monochromatic (t+1)-sets. The subgroup is represented as the acting group itself.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_25143

open Finset

noncomputable def imageAction {G X : Type} [Group G] [MulAction G X] [DecidableEq X]
    (g : G) (T : Finset X) : Finset X := T.image (g • ·)

def avoids {X Color : Type} [DecidableEq X] (t : ℕ) (c : Finset X → Color) : Prop :=
  ∀ S, S.card = t + 1 → ¬ ∃ b, ∀ T, T ⊆ S → T.card = t → c T = b

theorem main : ∀ (G X Color : Type) [Group G] [MulAction G X] [DecidableEq X]
    (t : ℕ) (S : Finset X) (c : Finset X → Color),
    2 ≤ t → S.card = t + 1 →
    (∀ (g : G) T, T.card = t → c (imageAction g T) = c T) →
    (∀ x ∈ S, ∀ y ∈ S, ∃ g : G, imageAction g S = S ∧ g • x = y) →
    (∃ b, ∀ T, T ⊆ S → T.card = t → c T = b) ∧ ¬ avoids t c := by
  sorry

end OMA.S_arxiv_2611_25143