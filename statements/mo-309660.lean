import Mathlib

/-!
# Symmetric squares of two-by-two real matrices

Source: https://mathoverflow.net/questions/309660

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For n=2 and k=2, the square has equal off-diagonal entries precisely when the
original matrix is symmetric or has trace zero. This characterizes membership
in the displayed set Y₂ in dimension two, but does not prove the dimension
conjecture in higher dimensions.
-/
namespace OMA.S_mo_309660

noncomputable def M (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;c,d]

theorem main : ∀ (a b c d : ℝ),
    (M a b c d * M a b c d) 0 1 = (M a b c d * M a b c d) 1 0 ↔
      b = c ∨ a+d = 0 := by
  sorry
end OMA.S_mo_309660
