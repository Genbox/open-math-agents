import Mathlib

/-!
# A family of Lorentz transformations in 1+1 dimensions
MathOverflow question 371217 asks about conformal diffeomorphisms of
Minkowski space. We verify an explicit family in 1+1 dimensions: whenever
 a²−b²=1, the linear map (x,t)↦(ax+bt,bx+at) preserves x²−t² and its
inverse is obtained by replacing b by -b. This gives conformal factor one;
no classification in higher dimensions is claimed.

Source: https://mathoverflow.net/questions/371217
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_371217

theorem main : ∀ a b x t : ℝ, a^2-b^2=1 →
    (a*x+b*t)^2-(b*x+a*t)^2=x^2-t^2 ∧
    a*(a*x+b*t)-b*(b*x+a*t)=x ∧
    -b*(a*x+b*t)+a*(b*x+a*t)=t := by sorry

end OMA.S_mo_371217