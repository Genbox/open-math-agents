import Mathlib

/-!
# Proportional bankruptcy allocation and SCRB

Source: https://arxiv.org/abs/2611.29640, Proposition 3.9.
Authors: M. G. Fiestras-Janeiro, A. Meca and A. Saavedra-Nieves.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.

The paper's two allocation rules coincide. This states the same identity for
arbitrary finite individual costs, separable costs, and total cost, assuming
nonnegative claims as in the group-buying model. Thus it applies beyond the
paper's particular price function. The zero-claim case uses Lean's totalized
real division.
-/

namespace OMA.S_arxiv_2611_29640

noncomputable def claims {n : ℕ} (c s : Fin n → ℝ) (i : Fin n) : ℝ := c i - s i
noncomputable def totalClaims {n : ℕ} (c s : Fin n → ℝ) : ℝ := ∑ i, claims c s i
noncomputable def estate {n : ℕ} (c : Fin n → ℝ) (C : ℝ) : ℝ := (∑ i, c i) - C
noncomputable def nonseparable {n : ℕ} (s : Fin n → ℝ) (C : ℝ) : ℝ := C - ∑ i, s i
noncomputable def bankruptcyCost {n : ℕ} (c s : Fin n → ℝ) (C : ℝ) (i : Fin n) : ℝ :=
  c i - claims c s i / totalClaims c s * estate c C
noncomputable def scrb {n : ℕ} (c s : Fin n → ℝ) (C : ℝ) (i : Fin n) : ℝ :=
  s i + claims c s i / totalClaims c s * nonseparable s C

theorem main : ∀ (n : ℕ) (c s : Fin n → ℝ) (C : ℝ),
    (∀ i, 0 ≤ claims c s i) → ∀ i, bankruptcyCost c s C i = scrb c s C i := by
  sorry

end OMA.S_arxiv_2611_29640