import OMAStatements.S_arxiv_2607_09105
import Mathlib
open OMA.S_arxiv_2607_09105

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_09105.main := by
  intro x y n
  induction n with
  | zero => simp [U]
  | succ n ih =>
    change U x y (n+2)^2 - U x y (n+1)*(x*U x y (n+2)-y*U x y (n+1)) = y^(n+1)
    rw [pow_succ]
    have hrec : U x y (n+2) = x*U x y (n+1)-y*U x y n := rfl
    linear_combination y*ih + U x y (n+2)*hrec