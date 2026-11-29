import Mathlib

/-!
# Families of k-sets that cannot be avoided by a 2-coloring

The question defines `s(k)` as the smallest number of `k`-element sets such that, in every
coloring of the underlying items with two colors, at least one set is single-colored. It states
`s(1) = 1` and `s(2) = 3` as easy facts. Formalized here: the claim `s(2) = 3`, i.e. a family of
three 2-element sets over a 3-element ground set exists in which every 2-coloring has a
single-colored set (the triangle), and over any ground set type, any family of at most two
2-element sets admits a 2-coloring with no single-colored set. The question for `k >= 3` is not
covered.

Source: https://mathoverflow.net/questions/289791
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_289791

theorem main :
    (∃ F : Finset (Finset (Fin 3)), F.card = 3 ∧ (∀ A ∈ F, A.card = 2) ∧
      ∀ c : Fin 3 → Bool, ∃ A ∈ F, ∃ b : Bool, ∀ x ∈ A, c x = b) ∧
    (∀ (α : Type) (F : Finset (Finset α)), F.card ≤ 2 → (∀ A ∈ F, A.card = 2) →
      ∃ c : α → Bool, ∀ A ∈ F, ¬ ∃ b : Bool, ∀ x ∈ A, c x = b) := by sorry

end OMA.S_mo_289791
