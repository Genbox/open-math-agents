import Mathlib

/-!
# Higher-power inverse functional identities and Frobenius collision obstructions

Source: https://arxiv.org/abs/2607.09669, Lemma 2.2, characteristic-zero case
Author: Mohsen Aliabadi.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

An additive map is linear over the prime field in characteristic zero.
We state this for arbitrary rational vector spaces, a generalization of the
lemma's division-ring case.
-/
namespace OMA.S_arxiv_2607_09669

theorem main : ∀ (V W : Type) [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W] (f : V →+ W) (q : ℚ) (x : V),
    f (q • x) = q • f x := by
  sorry
end OMA.S_arxiv_2607_09669