import Mathlib

/-!
# Monotonicity of a family of Collatz-type maps

Source: https://arxiv.org/abs/2611.10311, Lemma 2.2.
Author: Oleg Vasilyev.

Enlarging the set of upward-step exponents increases the run length, the
odd-to-odd map, and the one-step map pointwise. The maps are evaluated at
positive integers, and the odd-to-odd map is restricted to odd integers.
-/

namespace OMA.S_arxiv_2611_10311

open Classical

noncomputable def run (S : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if m + 1 ∈ S then run S m + 1 else 0

noncomputable def valuation (x : ℕ) : ℕ := x.factorization 2
noncomputable def oddPart (x : ℕ) : ℕ := x / 2 ^ valuation x
noncomputable def step (S : Set ℕ) (x : ℕ) : ℕ :=
  if valuation x = 0 then (3 * x + 1) / 2
  else if valuation x ∈ S then (3 * x) / 2 else oddPart x
noncomputable def oddStep (S : Set ℕ) (x : ℕ) : ℕ :=
  let m := valuation (3 * x + 1) - 1
  3 ^ run S m * ((3 * x + 1) / 2 ^ (m + 1))

theorem main : ∀ S S' : Set ℕ, S ⊆ S' →
    (∀ m, run S m ≤ run S' m) ∧
    (∀ x, 0 < x → x % 2 = 1 → oddStep S x ≤ oddStep S' x) ∧
    (∀ x, 0 < x → step S x ≤ step S' x) := by
  sorry

end OMA.S_arxiv_2611_10311