import Mathlib

/-!
# LU decomposition of a plane rotation
The question looks for references on the LU decomposition of orthogonal or unitary matrices and
displays, for the plane rotation by angle `θ`, the factorization
`[[cos θ, sin θ], [-sin θ, cos θ]] = [[1, 0], [± tan θ, 1]] * [[cos θ, sin θ], [0, 1 / cos θ]]`.
This file formalizes the explicit `2 × 2` case as a correct identity for every `θ` with
`cos θ ≠ 0`; the sign in the lower-left entry of the unit lower triangular factor is `- tan θ`
(with `+ tan θ` the product would have lower-left entry `sin θ`, not `- sin θ`). The general
question about orthogonal or unitary matrices of higher size is not formalized.

Source: https://mathoverflow.net/questions/350530

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_350530

theorem main : ∀ θ : ℝ, Real.cos θ ≠ 0 →
    (!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, 0; -Real.tan θ, 1] * !![Real.cos θ, Real.sin θ; 0, 1 / Real.cos θ] := by sorry

end OMA.S_mo_350530
