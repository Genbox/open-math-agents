import Mathlib

/-!
For a one-factor Euler product, this gives the exact mean-square integral for
any nonzero real frequency ω (in particular ω = log 2, the first prime).

Source: https://mathoverflow.net/questions/230163
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_230163

theorem main : ∀ (ω T : ℝ), ω ≠ 0 →
    (∫ t in (0 : ℝ)..T, Complex.normSq (1 + Complex.exp ((ω * t : ℝ) * Complex.I))) =
      2 * T + 2 * Real.sin (ω * T) / ω := by sorry

end OMA.S_mo_230163