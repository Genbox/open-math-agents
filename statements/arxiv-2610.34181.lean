import Mathlib

/-!
# Monotonicity in the Riesz exponent
Rupert L. Frank, Bernard Helffer, and François Nicoleau, Optimal Riesz mean
inequalities for the Coulomb Hamiltonian, Lemma 3. Here the positive part of
x is written max x 0; both the inequality and equality criterion are included.

Source: https://arxiv.org/abs/2610.34181, Lemma 3
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_arxiv_2610_34181

theorem main : ∀ a γ η : ℝ, 0 < γ → γ < η →
    (max (1+a/γ) 0) ^ γ ≤ (max (1+a/η) 0) ^ η ∧
    (0 < 1+a/γ → ((max (1+a/γ) 0) ^ γ = (max (1+a/η) 0) ^ η ↔ a = 0)) := by sorry

end OMA.S_arxiv_2610_34181