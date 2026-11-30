import Mathlib

/-!
# One exact value of the gamma ratio

At s=2, the gamma ratio displayed in the question equals 8/√π. This is an
exact finite-value check, not a proof of the asymptotic Stirling expansion.

Source: https://mathoverflow.net/questions/416811
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_416811

theorem main : Real.Gamma ((2:ℝ)/2)^2 /
  ((2:ℝ)^(-(2:ℝ)) * Real.Gamma (2-1/2)) = 8/Real.sqrt Real.pi := by sorry

end OMA.S_mo_416811