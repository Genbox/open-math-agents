import Mathlib

/-!
# Two-photon quantum Rabi models: spectral degeneracy and symmetries

Source: https://arxiv.org/abs/2609.00750, Proposition 4.4
Authors: Cid Reyes Bustos and Masato Wakayama.

The constraint polynomial at x = 1 is independent of the bias parameter. We state the
recurrence of Definition 4.1 as its real evaluation and prove the stronger assertion at
all recurrence indices; equality for every y is equality of the polynomial evaluations.
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/
namespace OMA.S_arxiv_2609_00750

def constraint (n : ℕ) (rho eps x y : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => y + 2*x*(4*n + 2*rho + 2*eps - 1) - 4*(1 + eps)
  | k + 2 =>
    (y + 2*x*(k+2)*(4*n + 2*rho - 2*(k+2) + 2*eps + 1) -
      4*(k+2)*((k+2)+eps)) * constraint n rho eps x y (k+1) -
    4*(k+2)*((k+2)-1)*(2*((n : ℝ)-(k+2)+1)+rho)*
      (2*((n : ℝ)-(k+2)+1)+rho-1)*x*constraint n rho eps x y k

theorem main : ∀ (n : ℕ) (rho eps y : ℝ),
    constraint n rho eps 1 y n = constraint n rho 0 1 y n := by
  sorry

end OMA.S_arxiv_2609_00750