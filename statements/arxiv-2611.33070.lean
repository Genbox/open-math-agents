import Mathlib

/-!
# A coordinatewise conjugation identity
Source: https://arxiv.org/abs/2611.33070, proof of Lemma 5, equation (20)
Authors: Frej Dahlin, Hampus Nyberg
Formalization: AI-generated with Codex (model gpt-6), submitted by @Genbox.

This formalizes the coordinatewise composition identity used in the proof,
for arbitrary involutions and a map applied to one coordinate. The semigroup
and automorphism classification is not asserted here.
-/

namespace OMA.S_arxiv_2611_33070

theorem main :
    ∀ {ι α : Type} [DecidableEq ι] (f : ι → α → α) (i : ι) (rot : α → α),
      (∀ j x, f j (f j x) = x) → ∀ x : ι → α,
      (fun j => f j (if j = i then rot (f j (x j)) else f j (x j))) =
      (fun j => if j = i then f i (rot (f i (x i))) else x j) := by
  sorry

end OMA.S_arxiv_2611_33070