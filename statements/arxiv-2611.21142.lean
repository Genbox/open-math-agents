import Mathlib

/-!
# A comparison principle for translates of symmetric real-rooted polynomials and Cassini ovals

Source: https://arxiv.org/abs/2611.21142, Theorem 4.1 (parts (i) and (ii), inequality statements).
Author: Michael O. Oyengo.
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Let `f` be a non-constant complex polynomial all of whose zeros are real and lie in `[-1, 1]`, and
suppose `f` is even or odd. Let `a > 0`. The translate of the paper is `f (z / a) - λ f (w / a)`
with translating point `w = i b` in part (i) and `w = c` in part (ii).

(i) For `b` real and `|λ| ≤ 1`, every zero `z` of `f (z / a) - λ f (i b / a)` satisfies
    `|z² - a²| ≤ a² + b²`, i.e. lies in the Cassini region `K(a, a² + b²)`.
(ii) For `c` real with `|c| > a` and `|λ| ≥ 1`, every zero `z` of `f (z / a) - λ f (c / a)`
    satisfies `|z² - a²| ≥ c² - a²`, i.e. lies outside the interior of `K(a, c² - a²)`.

The hypothesis on `|λ|` is `≤ 1` in (i) and `≥ 1` in (ii): the text extraction of the paper lost
the inequality sign in (ii); `≥ 1` is the direction its proof uses, and with `|λ| ≤ 1` part (ii)
is false (take `λ = 0`).

Not covered: the equality clause of part (i) (equality forces `z = ± i b`, or `|λ| = 1` and
`f = C (x² - 1)^m`), and the corollaries on Chebyshev, Legendre and Gegenbauer polynomials.
The zero hypothesis is stated for the roots of `f` in `ℂ` (a multiset, with multiplicity), which
is the paper's hypothesis "all zeros in `[-1, 1]`".
-/

open Polynomial

namespace OMA.S_arxiv_2611_21142

theorem main :
    ∀ (f : ℂ[X]) (a b c : ℝ) (lam : ℂ),
      0 < f.natDegree →
      (∀ r ∈ f.roots, r.im = 0 ∧ -1 ≤ r.re ∧ r.re ≤ 1) →
      ((∀ x : ℂ, f.eval (-x) = f.eval x) ∨ (∀ x : ℂ, f.eval (-x) = -f.eval x)) →
      0 < a →
      (‖lam‖ ≤ 1 → ∀ z : ℂ, f.eval (z / a) = lam * f.eval (Complex.I * b / a) →
          ‖z ^ 2 - (a : ℂ) ^ 2‖ ≤ a ^ 2 + b ^ 2) ∧
      (a < |c| → 1 ≤ ‖lam‖ → ∀ z : ℂ, f.eval (z / a) = lam * f.eval ((c : ℂ) / a) →
          c ^ 2 - a ^ 2 ≤ ‖z ^ 2 - (a : ℂ) ^ 2‖) := by
  sorry

end OMA.S_arxiv_2611_21142
