import Mathlib

/-!
# The one-variable polynomial case

In the one-variable polynomial case of the question, a nonzero complex
polynomial with zero constant term has nonzero Jacobian (its derivative).
A nonzero polynomial with a root has isolated roots.

Source: https://mathoverflow.net/questions/116940
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_116940

theorem main : ∀ p : Polynomial ℂ, p ≠ 0 → p.eval 0 = 0 → p.derivative ≠ 0 := by sorry

end OMA.S_mo_116940