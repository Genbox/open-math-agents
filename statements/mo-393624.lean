import Mathlib

/-!
# Anti-Fermat numbers
The question calls an integer k an anti-Fermat number if a^n + b^n = c^n + k has a solution in
positive integers a, b, c, n with n > 2, and a pro-Fermat number otherwise. It states that 1 is
anti-Fermat since 9^3 + 10^3 = 12^3 + 1, and that 0 is pro-Fermat by Fermat's Last Theorem.
This file formalizes: (1) the definition of anti-Fermat, with the statement that 1 is
anti-Fermat; (2) only the exponents n = 3 and n = 4 of the statement that 0 is pro-Fermat
(the full Fermat's Last Theorem is not formalized). The actual questions about other pro-Fermat
numbers and densities are NOT formalized.

Source: https://mathoverflow.net/questions/393624

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_393624

/-- `k` is an anti-Fermat number: `a^n + b^n = c^n + k` with positive `a b c n`, `n > 2`. -/
def AntiFermat (k : ℤ) : Prop :=
  ∃ a b c n : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 2 < n ∧ (a : ℤ) ^ n + (b : ℤ) ^ n = (c : ℤ) ^ n + k

theorem main : AntiFermat 1 ∧
    ∀ n ∈ ({3, 4} : Finset ℕ), ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      (a : ℤ) ^ n + (b : ℤ) ^ n ≠ (c : ℤ) ^ n + 0 := by sorry

end OMA.S_mo_393624
