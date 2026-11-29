import Mathlib

/-!
# Power semigroups and two rigidity theorems for groups

Source: https://arxiv.org/abs/2606.01917, Lemma 3.1
Authors: Shuolin Liu and Salvatore Tringali
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

An identity of the semigroup of nonempty finite subsets is the singleton
of an identity element of the underlying semigroup. The hypotheses express
the identity property on singletons, which is equivalent to the full property.
-/
namespace OMA.S_arxiv_2606_01917

theorem main : ∀ (S : Type) [Semigroup S] [DecidableEq S] (E : Finset S),
    E.Nonempty →
    (∀ (x : S), E.image (fun y => y*x) = {x}) →
    (∀ (x : S), E.image (fun y => x*y) = {x}) →
    ∃ (e : S), E = {e} ∧ ∀ (x : S), e*x=x ∧ x*e=x := by
  sorry
end OMA.S_arxiv_2606_01917