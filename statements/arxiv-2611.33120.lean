import Mathlib

/-!
# The polynomial focusing step

Source: https://arxiv.org/abs/2611.33120, Lemma 3.4.
Authors: Peter Keevash and Jeck Lim.

A polynomial of degree at most n can be reduced to degree at most
⌈(k−1)n/k⌉ by subtracting at most its coefficient ℓ¹ norm many
degree-at-most-n basic polynomials. The remaining coefficient ℓ¹ norm
is at most 2^k times the original norm. Summands are recorded with
multiplicities, and n - n / k in natural arithmetic is the stated ceiling.
-/

namespace OMA.S_arxiv_2611_33120

open Polynomial
open scoped BigOperators

def coefficientNorm (p : Polynomial ℤ) : ℕ :=
  ∑ n ∈ p.support, (p.coeff n).natAbs

def IsBasic (k : ℕ) (p : Polynomial ℤ) : Prop :=
  ∃ (s : ℤ) (a : ℕ) (b : Fin k → ℕ), s.natAbs = 1 ∧
    p = C s * X ^ a * ∏ i : Fin k, (X ^ b i - 1)

theorem main :
    ∀ (k n : ℕ) (F : Polynomial ℤ), 0 < k → F.natDegree ≤ n →
    ∃ (S : Finset ℕ) (multiplicity : ℕ → ℕ) (term : ℕ → Polynomial ℤ),
      (∀ i ∈ S, IsBasic k (term i) ∧ (term i).natDegree ≤ n) ∧
      (∑ i ∈ S, multiplicity i) ≤ coefficientNorm F ∧
      let g := ∑ i ∈ S, multiplicity i • term i
      (F - g).natDegree ≤ n - n / k ∧
        coefficientNorm (F - g) ≤ 2 ^ k * coefficientNorm F := by
  sorry

end OMA.S_arxiv_2611_33120