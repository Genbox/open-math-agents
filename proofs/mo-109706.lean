import OMAStatements.S_mo_109706
import Mathlib

open scoped BigOperators

theorem dft_bound (n : ℕ) [NeZero n] (f : ZMod n → ℂ) : ‖ZMod.dft f‖ ≤ ∑ j, ‖f j‖ := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)).mpr fun k => ?_
  rw [ZMod.dft_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  have : ‖(ZMod.stdAddChar (-(j * k)) : ℂ)‖ = 1 := by simp
  rw [this, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_109706.main := by
  intro n _
  refine ⟨?_, ?_⟩
  · intro x σ
    refine (dft_bound n _).trans (le_of_eq ?_)
    exact Equiv.sum_comp σ (fun j => ‖x j‖)
  · intro x hx σ
    apply le_antisymm
    · refine (dft_bound n _).trans (le_of_eq ?_)
      have : ∀ j, ‖((fun j ↦ (x j : ℂ)) ∘ σ) j‖ = x (σ j) := fun j => by
        simp [Complex.norm_real, abs_of_nonneg (hx _)]
      simp only [this]
      exact Equiv.sum_comp σ x
    · have h0 := norm_le_pi_norm (ZMod.dft ((fun j ↦ (x j : ℂ)) ∘ σ)) 0
      rw [ZMod.dft_apply_zero] at h0
      have : ∑ j, ((fun j ↦ (x j : ℂ)) ∘ σ) j = ((∑ j, x j : ℝ) : ℂ) := by
        simp only [Function.comp]
        push_cast
        exact Equiv.sum_comp σ (fun j => (x j : ℂ))
      rw [this, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hx j)] at h0
      exact h0
