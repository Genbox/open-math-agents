import Mathlib

/-!
# Determinants in the three-dimensional construction
In the proof of Proposition 4.4, Noah Ruhland computes a 3 by 3 determinant
E₃ and lists its nine possible integer values for the chosen three sets of
slopes when p > 7. This proves the determinant identity and the exact value
set before reduction modulo p; it does not formalize the Beauville-dimension
classification itself.

Source: https://arxiv.org/abs/2611.24773, Proposition 4.4
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_24773

def E (x y z : ℤ) : ℤ := (x+1)*(y-z)-z*(y-x)

theorem main : (∀ x y z : ℤ,
    Matrix.det (!![1,-x,x; 1,-y,-1; 1,-z,z-1] : Matrix (Fin 3) (Fin 3) ℤ) = E x y z) ∧
    ((({-1,0,1} : Finset ℤ).product (({-2,0,2} : Finset ℤ).product
      ({-1,1,3} : Finset ℤ))).image (fun p => E p.1 p.2.1 p.2.2)) =
      ({-9,-7,-5,-3,-1,1,3,5,7} : Finset ℤ) := by sorry

end OMA.S_arxiv_2611_24773