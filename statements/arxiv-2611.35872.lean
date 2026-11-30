import Mathlib

/-!
# Matrix representations of Lucas sequences with arbitrary initial terms

Source: https://arxiv.org/abs/2611.35872, Section 2 (Lemma 2.1, Lemma 2.2, Lemma 2.3 and Corollary 2.5).

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For integers `p, q` and initial terms `a, b`, the Lucas sequences are
`u_0 = a, u_1 = b, u_{n+1} = p u_n - q u_{n-1}` and
`v_0 = 2b - a p, v_1 = b p - 2 a q, v_{n+1} = p v_n - q v_{n-1}`.
With `M = [[0,1],[-q,p]]` and `E = [[b - a p, a], [-q a, b]]` the paper shows
`M^n E = [[-q u_{n-1}, u_n], [-q u_n, u_{n+1}]]`, `v_n = u_{n+1} - q u_{n-1} = trace (M^n E)`,
`trace ((M^n E)^2) = D u_n^2 + 2 det (M^n E)` with `D = p^2 - 4q`, and the Whitney-type
characterisation `D m^2 + 4 det (M^n E) = (trace (M^n E))^2` iff `m = ± u_n`
(the paper writes `m = u_n`; only `m^2 = u_n^2` is determined, so the sign is included here).

Covered: arbitrary integers `p, q, a, b` with `D = p^2 - 4q ≠ 0`, and the exponent `n + 1 ≥ 1`
(written with the index shifted so that `u_{n-1}` is `u n`; sequences are indexed by `ℕ`, the
negative-index extension of the paper is not formalised).
-/

namespace OMA.S_arxiv_2611_35872

/-- Companion matrix `M = [[0,1],[-q,p]]`. -/
def compMat (p q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -q, p]

/-- The matrix `E(a,b) = [[b - a p, a], [-q a, b]]`. -/
def initMat (p q a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![b - a * p, a; -q * a, b]

/-- Lucas sequence `u` with initial terms `u_0 = a`, `u_1 = b`. -/
def lucasU (p q a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | n + 2 => p * lucasU p q a b (n + 1) - q * lucasU p q a b n

/-- Lucas sequence `v` with initial terms `v_0 = 2b - a p`, `v_1 = b p - 2 a q`. -/
def lucasV (p q a b : ℤ) : ℕ → ℤ
  | 0 => 2 * b - a * p
  | 1 => b * p - 2 * a * q
  | n + 2 => p * lucasV p q a b (n + 1) - q * lucasV p q a b n

theorem main : ∀ (p q a b : ℤ), p ^ 2 - 4 * q ≠ 0 → ∀ n : ℕ,
    (compMat p q ^ (n + 1) * initMat p q a b =
      !![-q * lucasU p q a b n, lucasU p q a b (n + 1);
         -q * lucasU p q a b (n + 1), lucasU p q a b (n + 2)]) ∧
    (lucasV p q a b (n + 1) = lucasU p q a b (n + 2) - q * lucasU p q a b n) ∧
    (lucasV p q a b (n + 1) = Matrix.trace (compMat p q ^ (n + 1) * initMat p q a b)) ∧
    (Matrix.trace ((compMat p q ^ (n + 1) * initMat p q a b) ^ 2) =
      (p ^ 2 - 4 * q) * lucasU p q a b (n + 1) ^ 2 +
        2 * Matrix.det (compMat p q ^ (n + 1) * initMat p q a b)) ∧
    (∀ m : ℤ, (p ^ 2 - 4 * q) * m ^ 2 + 4 * Matrix.det (compMat p q ^ (n + 1) * initMat p q a b) =
        (Matrix.trace (compMat p q ^ (n + 1) * initMat p q a b)) ^ 2 ↔
      (m = lucasU p q a b (n + 1) ∨ m = -lucasU p q a b (n + 1))) := by
  sorry

end OMA.S_arxiv_2611_35872
