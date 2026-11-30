import Mathlib

/-!
# A two-dimensional conjugation identity

Source: https://mathoverflow.net/questions/383352

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

In dimension two, both a nilpotent endomorphism annihilating the first basis vector
and the unipotent subgroup in the question's remark have the displayed forms.
Their conjugation is independent of the group parameter. This proves that
algebraic identity, not the general subgroup assertion.
-/
namespace OMA.S_mo_383352

noncomputable def A (a : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![0, a; 0, 0]
noncomputable def U (t : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, t; 0, 1]

theorem main (a t : ℚ) : U (-t) * A a * U t = A a := by
  sorry
end OMA.S_mo_383352