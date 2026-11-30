import Mathlib

/-!
# Variance assumptions alone give no deterministic trace bound
For n=2 take B=[[0,1],[1,0]] and let every entry of A equal X, where X=t
with probability 1/(2t²+1) and X=−1/(2t) otherwise. For t>0, X has mean
0 and variance 1/2, yet the trace on the first outcome equals 4t³. Thus no
finite deterministic upper bound follows from the stated entrywise moment
assumptions alone; further assumptions or a probabilistic bound are needed.
Source: https://mathoverflow.net/questions/397041
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_397041

def A (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x,x;x,x]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
def hadamard (M N : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => M i j * N i j

theorem main : ∀ t : ℝ, 0 < t →
    let p := 1/(2*t^2+1)
    let q := 1-p
    let y := -1/(2*t)
    0 < p ∧ 0 < q ∧ p+q=1 ∧ p*t+q*y=0 ∧ p*t^2+q*y^2=1/2 ∧
    Matrix.trace (A t * A t * hadamard (A t) B) = 4*t^3 ∧
    (∀ C : ℝ, ∃ s : ℝ, 0 < s ∧ C < Matrix.trace (A s * A s * hadamard (A s) B)) := by sorry

end OMA.S_mo_397041