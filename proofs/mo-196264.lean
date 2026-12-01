import OMAStatements.S_mo_196264
import Mathlib

open OMA.S_mo_196264

theorem OMA.solution : type_of% @OMA.S_mo_196264.main := by
  intro G _ T _ Γ _ _ _ hT
  have spec : ∀ y z : T, coordinate hT y z • y = z := fun y z => (Classical.choose_spec (hT y z)).1
  have uniq : ∀ (y z : T) (g : G), g • y = z → g = coordinate hT y z :=
    fun y z g h => (Classical.choose_spec (hT y z)).2 g h
  have key : ∀ (y : T) (σ : Γ) (z : T), coordinate hT y (σ • y) • z = σ • z := by
    intro y σ z
    have hz : z = coordinate hT y z • y := (spec y z).symm
    have h1 : coordinate hT y (σ • y) • coordinate hT y z • y
        = coordinate hT y z • coordinate hT y (σ • y) • y := by
      rw [← mul_smul, ← mul_smul, mul_comm]
    calc coordinate hT y (σ • y) • z
        = coordinate hT y (σ • y) • coordinate hT y z • y := by rw [spec y z]
      _ = coordinate hT y z • coordinate hT y (σ • y) • y := h1
      _ = coordinate hT y z • σ • y := by rw [spec y (σ • y)]
      _ = σ • coordinate hT y z • y := (smul_comm σ (coordinate hT y z) y).symm
      _ = σ • z := by rw [spec y z]
  have diag : ∀ y : T, coordinate hT y y = 1 := fun y =>
    (uniq y y 1 (one_smul G y)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro y σ
    rw [diag, diag]; simp
  · intro y z σ
    exact uniq z (σ • z) _ (key y σ z)
  · intro y
    refine ⟨{ toFun := fun σ => coordinate hT y (σ • y)
              map_one' := by simp [diag]
              map_mul' := ?_ }, fun σ => rfl⟩
    intro σ τ
    show coordinate hT y ((σ * τ) • y) = coordinate hT y (σ • y) * coordinate hT y (τ • y)
    symm
    apply uniq
    rw [mul_smul, spec y (τ • y), key y σ (τ • y), mul_smul]
