import Mathlib

/-!
# Extending two binary vectors to a lattice basis

Source: https://arxiv.org/abs/2611.31219, Lemma 10,
by Djordje Baralić and Riste Škrekovski.

Two distinct nonzero binary vectors extend to an integral basis.
The integer points of their rational span are exactly their
integer linear combinations.
-/

namespace OMA.S_arxiv_2611_31219

def Binary {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ i, a i = 0 ∨ a i = 1

theorem main :
    ∀ (n : ℕ) (a b : Fin n → ℤ), Binary a → Binary b → a ≠ 0 → b ≠ 0 → a ≠ b →
      (∃ (i j : Fin n) (B : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
        i ≠ j ∧ B i = a ∧ B j = b) ∧
      (∀ x : Fin n → ℤ,
        (∃ u v : ℚ, ∀ r, (x r : ℚ) = u * (a r : ℚ) + v * (b r : ℚ)) ↔
        (∃ u v : ℤ, ∀ r, x r = u * a r + v * b r)) := by
  sorry

end OMA.S_arxiv_2611_31219