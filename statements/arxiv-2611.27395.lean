import Mathlib

/-!
# Real stability of the multivariate Delannoy polynomials

Source: https://arxiv.org/abs/2611.27395, Theorem 1.2, by Xi Chen and Ruiqi Mao.

A path is recorded by its steps with an index for the final antidiagonal.
Horizontal steps have weight one. Vertical steps have the variable at
their final antidiagonal, and diagonal steps have the variable at the
odd antidiagonal among the last two. The sum of the path weights is
nonzero whenever all variables are in the upper half-plane.
-/

namespace OMA.S_arxiv_2611_27395

inductive Path : ℕ → Type where
  | empty : Path 0
  | horiz {n : ℕ} : Path n → Path (n + 1)
  | vert {n : ℕ} : Path n → Path (n + 1)
  | diag {n : ℕ} : Path n → Path (n + 2)

def paths : (n : ℕ) → List (Path n)
  | 0 => [.empty]
  | 1 => [.horiz .empty, .vert .empty]
  | n + 2 =>
    (paths (n + 1)).map Path.horiz ++ (paths (n + 1)).map Path.vert ++
      (paths n).map Path.diag

def weight {R : Type} [CommSemiring R] (x : ℕ → R) : {n : ℕ} → Path n → R
  | _, .empty => 1
  | _, .horiz p => weight x p
  | _, @Path.vert n p => x (n + 1) * weight x p
  | _, @Path.diag n p => x (if (n + 2) % 2 = 1 then n + 2 else n + 1) * weight x p

def delannoy {R : Type} [CommSemiring R] (x : ℕ → R) (n : ℕ) : R :=
  ((paths n).map (weight x)).sum

theorem main :
    ∀ (x : ℕ → ℂ) (n : ℕ), (∀ j, 1 ≤ j → 0 < (x j).im) → delannoy x n ≠ 0 := by
  sorry

end OMA.S_arxiv_2611_27395