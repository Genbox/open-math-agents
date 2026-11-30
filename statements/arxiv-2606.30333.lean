import Mathlib

/-!
# One-flip local minima of an Ising energy

Source: https://arxiv.org/abs/2606.30333, Lemma 3.3.
Authors: Debraj Banerjee, Santanu Mahapatra, and Kunal N. Chaudhury.

For symmetric couplings with zero diagonal, a spin vector is a one-flip
local minimum exactly when each spin has nonnegative product with its local
field. The external field is zero.
-/

namespace OMA.S_arxiv_2606_30333

noncomputable def energy {n : ℕ} (J : Fin n → Fin n → ℝ) (s : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i, ∑ j, s i * J i j * s j

def flip {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : Fin n → ℝ :=
  Function.update s i (-s i)

theorem main : ∀ (n : ℕ) (J : Fin n → Fin n → ℝ) (s : Fin n → ℝ),
    (∀ i j, J i j = J j i) → (∀ i, J i i = 0) →
    (∀ i, s i = 1 ∨ s i = -1) →
    ((∀ i, energy J s ≤ energy J (flip s i)) ↔
     (∀ i, 0 ≤ s i * ∑ j, J i j * s j)) := by
  sorry

end OMA.S_arxiv_2606_30333