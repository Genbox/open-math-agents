import Mathlib

/-!
# Orthonormality of the integer exponentials on a union of intervals

Source: https://arxiv.org/abs/2611.33606, Proposition 2.1 (Kadec'-type theorem for finite unions
of intervals)
Credit: @Genbox

Let `M ≥ 2`, `0 = a₁ < a₂ < ... < a_M < a_{M+1} = 1` and integers `-k = l₁ < l₂ < ... < l_M = k-1`.
The set `J = ⋃ⱼ (lⱼ + aⱼ, lⱼ + aⱼ₊₁)` is a finite union of intervals of total length `1`.
Proposition 2.1 says that the exponentials `e_n(x) = exp(2πinx)`, `n ∈ ℤ`, form an orthonormal
basis of `L²(J)`.

`main` formalizes the orthonormality half: for all `n, m ∈ ℤ` the inner product
`⟨e_n, e_m⟩_{L²(J)} = ∑ⱼ ∫_{lⱼ+aⱼ}^{lⱼ+aⱼ₊₁} e_n(x) conj(e_m(x)) dx` equals `1` if `n = m` and
`0` otherwise. Indices are shifted to `j = 0, ..., M-1` (so `a 0 = 0`, `a M = 1`). Completeness
of the system in `L²(J)` is not formalized here.

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_33606

open Complex

/-- Proposition 2.1 of arXiv:2611.33606 (orthonormality part). -/
theorem main : ∀ (M k : ℕ) (a : ℕ → ℝ) (l : ℕ → ℤ), 2 ≤ M →
    a 0 = 0 → a M = 1 → (∀ j, j < M → a j < a (j + 1)) →
    l 0 = -(k : ℤ) → l (M - 1) = (k : ℤ) - 1 → (∀ j, j + 1 < M → l j < l (j + 1)) →
    ∀ n m : ℤ,
      ∑ j ∈ Finset.range M, ∫ x in ((l j : ℝ) + a j)..((l j : ℝ) + a (j + 1)),
          Complex.exp (2 * Real.pi * I * (n : ℂ) * (x : ℂ)) *
            (starRingEnd ℂ) (Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)))
        = if n = m then 1 else 0 := by
  sorry

end OMA.S_arxiv_2611_33606
