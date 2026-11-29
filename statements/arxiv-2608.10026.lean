import Mathlib

/-!
# Decomposition-closed sublattices as minimizer sets

Source: https://arxiv.org/abs/2608.10026, Proposition 1
Authors: Ahmet Alkan and Kemal Yıldız.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For a modular real-valued function on a lattice, the set of global minimizers
is closed under meet and join. If the endpoints of a decomposition are
minimizers, both elements of the decomposition are minimizers. The proof does
not need the paper's finiteness assumption.
-/
namespace OMA.S_arxiv_2608_10026

def minimizer {S : Type} (f : S → ℝ) (x : S) : Prop := ∀ y, f x ≤ f y

theorem main : ∀ (S : Type) [Lattice S] (f : S → ℝ),
    (∀ x y, f x + f y = f (x ⊓ y) + f (x ⊔ y)) →
    (∀ x y, minimizer f x → minimizer f y → minimizer f (x ⊓ y) ∧ minimizer f (x ⊔ y)) ∧
    (∀ a b x y, minimizer f a → minimizer f b → x ⊓ y = a → x ⊔ y = b →
      minimizer f x ∧ minimizer f y) := by
  sorry
end OMA.S_arxiv_2608_10026