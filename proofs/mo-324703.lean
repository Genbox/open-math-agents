import OMAStatements.S_mo_324703
import Mathlib

open MeasureTheory
open scoped ENNReal BigOperators
open OMA.S_mo_324703

theorem OMA.solution : type_of% @OMA.S_mo_324703.main := by
  intro X Y _ _ _ _ n m _ _ x y γ
  classical
  have hmapsum : ∀ (S : Finset (X × Y)) (w : X × Y → ℝ≥0∞) {Z : Type} [MeasurableSpace Z]
      (p : X × Y → Z), Measurable p →
      (∑ z ∈ S, w z • Measure.dirac z).map p = ∑ z ∈ S, w z • Measure.dirac (p z) := by
    intro S w Z _ p hp
    rw [Measure.map_finset_sum hp.aemeasurable]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Measure.map_smul, Measure.map_dirac' hp]
  have hsupp : ∀ {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z] {k : ℕ} (v : Fin k → Z),
      empirical v (sampleValues v)ᶜ = 0 := by
    intro Z _ _ k v
    unfold empirical
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
    have : ∀ i, Measure.dirac (v i) (sampleValues v)ᶜ = 0 := by
      intro i
      rw [Measure.dirac_apply' _ (Finset.measurableSet _).compl]
      simp [sampleValues]
    simp [this]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨w, hγ, h1, h2⟩ => ?_⟩
  · set S := sampleValues x ×ˢ sampleValues y with hS
    have hnull : γ (↑S : Set (X × Y))ᶜ = 0 := by
      have hsub : (↑S : Set (X × Y))ᶜ ⊆ (Prod.fst ⁻¹' (sampleValues x : Set X)ᶜ) ∪ (Prod.snd ⁻¹' (sampleValues y : Set Y)ᶜ) := by
        intro z hz
        simp only [hS, Finset.coe_product, Set.mem_compl_iff, Set.mem_prod, not_and_or] at hz
        simpa [Set.mem_union] using hz
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · have := Measure.map_apply measurable_fst (Finset.measurableSet (sampleValues x)).compl (μ := γ)
        rw [h1] at this
        simpa [hsupp x] using this.symm
      · have := Measure.map_apply measurable_snd (Finset.measurableSet (sampleValues y)).compl (μ := γ)
        rw [h2] at this
        simpa [hsupp y] using this.symm
    have hγ : γ = ∑ z ∈ S, γ {z} • Measure.dirac z := by
      ext s hs
      rw [← measure_inter_conull hnull]
      have hT : s ∩ (↑S : Set (X × Y)) = ↑(S.filter (· ∈ s)) := by
        ext z; simp [and_comm]
      rw [hT, ← sum_measure_singleton]
      simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : z ∈ s <;> simp [h]
    refine ⟨fun z => γ {z}, hγ, ?_, ?_⟩
    · rw [← h1]
      conv_rhs => rw [hγ]
      rw [hmapsum S _ _ measurable_fst]
    · rw [← h2]
      conv_rhs => rw [hγ]
      rw [hmapsum S _ _ measurable_snd]
  · refine ⟨?_, ?_⟩
    · rw [hγ, hmapsum _ _ _ measurable_fst, h1]
    · rw [hγ, hmapsum _ _ _ measurable_snd, h2]
