import Mathlib

/-!
# Quadruples of integers whose elementary symmetric functions are perfect squares

Source: https://arxiv.org/abs/2611.29568, Section 2 (A. Choudhry).

Four positive integers `a₁, …, a₄` are sought whose four elementary symmetric functions
`s₁, …, s₄` are all perfect squares. The paper takes `a_i = m x_i` with
`x₁ = f g², x₂ = f h², x₃ = g f², x₄ = g h²` (its (2.6)) and `m = x₁ + x₂ + x₃ + x₄ = (f+g)(fg+h²)`
(its (2.7)); then `s₁, s₃, s₄` are squares automatically, and `s₂` is a square exactly when
`y² = f g h⁴ + f g (f+g)² h² + f³ g³` (its (2.10)).

`main` states two things: (1) for all positive integers `f, g, h` admitting an integer `y` with
equation (2.10), the four integers above have all four elementary symmetric functions
(`Multiset.esymm`) perfect squares and are positive; (2) the quadruple `{420, 525, 1344, 1680}`
named in the paper (reduced form of the `(f, g, h) = (4, 5, 8)` solution) has all four elementary
symmetric functions perfect squares. Not covered: the paper's claim that this is the smallest
such quadruple (computer search) and the elliptic-curve argument for infinitely many solutions.
-/

namespace OMA.S_arxiv_2611_29568

theorem main :
    (∀ f g h y : ℕ, 0 < f → 0 < g → 0 < h →
      y ^ 2 = f * g * h ^ 4 + f * g * (f + g) ^ 2 * h ^ 2 + f ^ 3 * g ^ 3 →
      ∀ a : Multiset ℕ,
        a = {(f + g) * (f * g + h ^ 2) * (f * g ^ 2), (f + g) * (f * g + h ^ 2) * (f * h ^ 2),
             (f + g) * (f * g + h ^ 2) * (g * f ^ 2), (f + g) * (f * g + h ^ 2) * (g * h ^ 2)} →
        (∀ x ∈ a, 0 < x) ∧ ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ), IsSquare (a.esymm k)) ∧
    (∀ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      IsSquare (({420, 525, 1344, 1680} : Multiset ℕ).esymm k)) := by
  sorry

end OMA.S_arxiv_2611_29568
