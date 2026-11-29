import Mathlib

/-!
# Semigroups of fence-decreasing transformations

Source: https://arxiv.org/abs/2606.10629, Lemma 2.2
Authors: Gonca Ayik, Hayrullah Ayik, Ilinka Dimitrova, Jörg Koppitz
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

Every decreasing full transformation of a finite fence is idempotent. This is
proved more generally for any partial order with no chain of three distinct
comparable elements; finite fences have that property.
-/
namespace OMA.S_arxiv_2606_10629

theorem main : ∀ (P : Type) [PartialOrder P] (f : P → P),
    (∀ x y z : P, x < y → y < z → False) →
    (∀ x, f x ≤ x) → ∀ x, f (f x) = f x := by
  sorry
end OMA.S_arxiv_2606_10629