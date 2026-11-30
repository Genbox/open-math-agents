import OMAStatements.S_mo_132743
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132743.main := by
  intro F inst N S i c hc
  classical
  constructor
  · constructor
    · intro hm
      by_contra hi
      have hspan : Submodule.span F {v : Fin N → F | ∃ j ∈ S, v = Pi.single j 1} ≤
          LinearMap.ker (LinearMap.proj i : (Fin N → F) →ₗ[F] F) := by
        apply Submodule.span_le.mpr
        intro v hv
        rcases hv with ⟨j,hj,rfl⟩
        change (Pi.single (M := fun _ : Fin N => F) j (1:F)) i = 0
        have hne : i ≠ j := by intro h; subst j; exact hi hj
        simp [LinearMap.proj_apply, Pi.single_apply, hne]
      have hz := (LinearMap.mem_ker.mp (hspan hm))
      simp only [LinearMap.proj_apply, Pi.single_eq_same] at hz
      exact hc hz
    · intro hi
      have hbase : Pi.single i (1:F) ∈ Submodule.span F {v : Fin N → F | ∃ j ∈ S, v = Pi.single j 1} :=
        Submodule.subset_span ⟨i,hi,rfl⟩
      have hmul := Submodule.smul_mem _ c hbase
      rw [← Pi.single_smul] at hmul
      simpa using hmul
  · simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)