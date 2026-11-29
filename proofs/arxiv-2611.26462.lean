import OMAStatements.S_arxiv_2611_26462

open OMA.S_arxiv_2611_26462

private theorem spectrum_bounded {A : Type} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (y : A) : BddAbove (spectralNorms y) := by
  refine ⟨‖y‖, ?_⟩
  rintro r ⟨c, hc, z, hz, rfl⟩
  calc
    ‖z‖ ≤ ‖y * c‖ := spectrum.norm_le_norm_of_mem hz
    _ ≤ ‖y‖ * ‖c‖ := norm_mul_le _ _
    _ ≤ ‖y‖ := mul_le_of_le_one_right (norm_nonneg _) hc

private theorem zero_mem_norms {A : Type} [NormedRing A] [Nontrivial A]
    [NormedAlgebra ℂ A] (y : A) : 0 ∈ spectralNorms y := by
  refine ⟨0, by simp, 0, ?_, by simp⟩
  rw [mul_zero, spectrum.zero_eq]
  exact Set.mem_singleton 0

private theorem norm_le_envelope_mul {A : Type} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (y c : A) {z : ℂ}
    (hz : z ∈ spectrum ℂ (y * c)) : ‖z‖ ≤ envelope y * ‖c‖ := by
  by_cases hc : c = 0
  · simpa [hc] using spectrum.norm_le_norm_of_mem hz
  let s : ℂ := ‖c‖
  have hs : ‖s‖ = ‖c‖ := by simp [s]
  have hc₀ : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hs₀ : s ≠ 0 := by
    intro h
    apply hc₀
    rw [← hs, h, norm_zero]
  let t : ℂˣ := Units.mk0 s⁻¹ (inv_ne_zero hs₀)
  have ht : ‖(t : ℂ)‖ = ‖c‖⁻¹ := by
    change ‖s⁻¹‖ = ‖c‖⁻¹
    rw [norm_inv, hs]
  have htc : ‖(t : ℂ) • c‖ ≤ 1 := by
    rw [norm_smul, ht, inv_mul_cancel₀ hc₀]
  have htz : t • z ∈ spectrum ℂ ((t : ℂ) • (y * c)) :=
    spectrum.smul_mem_smul_iff.mpr hz
  rw [← mul_smul_comm] at htz
  have hmem : ‖t • z‖ ∈ spectralNorms y := ⟨(t : ℂ) • c, htc, t • z, htz, rfl⟩
  have hle := le_csSup (spectrum_bounded y) hmem
  change ‖(t : ℂ) * z‖ ≤ envelope y at hle
  rw [norm_mul, ht, ← div_eq_inv_mul] at hle
  exact (div_le_iff₀ (norm_pos_iff.mpr hc)).mp hle

private theorem envelope_add_le {A : Type} [NormedRing A] [NormOneClass A] [Nontrivial A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (y h : A) :
    envelope (y + h) ≤ envelope y + ‖h‖ := by
  apply csSup_le ⟨0, zero_mem_norms (y + h)⟩
  rintro _ ⟨c, hc, z, hz, rfl⟩
  by_contra! hlarge
  have hy : 0 ≤ envelope y := le_csSup (spectrum_bounded y) (zero_mem_norms y)
  have hhc : ‖h * c‖ ≤ ‖h‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hc)
  have hres : z ∈ resolventSet ℂ (h * c) :=
    spectrum.mem_resolventSet_of_norm_lt (by linarith)
  obtain ⟨u, hu⟩ := spectrum.mem_resolventSet_iff.mp hres
  let v : A := ↑u⁻¹
  have huv : (u : A) * v = 1 := u.mul_inv
  have hvu : v * (u : A) = 1 := u.inv_mul
  have hlin : (algebraMap ℂ A z) * v = 1 + (h * c) * v := by
    rw [hu, sub_mul] at huv
    exact sub_eq_iff_eq_add.mp huv
  have hnorm : (‖z‖ - ‖h‖) * ‖v‖ ≤ 1 := by
    calc
      (‖z‖ - ‖h‖) * ‖v‖ = ‖(algebraMap ℂ A z) * v‖ - ‖h‖ * ‖v‖ := by
        rw [sub_mul, ← Algebra.smul_def, norm_smul]
      _ ≤ 1 := by
        rw [hlin]
        have e₁ := norm_add_le (1 : A) ((h * c) * v)
        have e₂ := norm_mul_le (h * c) v
        have e₃ := mul_le_mul_of_nonneg_right hhc (norm_nonneg v)
        rw [norm_one] at e₁
        linarith
  have hcv : ‖c * v‖ ≤ ‖v‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  have hsmall : envelope y * ‖c * v‖ < 1 := by
    have hmul : envelope y * ‖v‖ < 1 := by
      rcases eq_or_lt_of_le (norm_nonneg v) with hzv | hpv
      · rw [← hzv, mul_zero]
        exact zero_lt_one
      · exact (mul_lt_mul_of_pos_right (by linarith) hpv).trans_le hnorm
    exact (mul_le_mul_of_nonneg_left hcv hy).trans_lt hmul
  have hunit : IsUnit (1 - y * (c * v)) := by
    by_contra hn
    have hone : (1 : ℂ) ∈ spectrum ℂ (y * (c * v)) :=
      spectrum.mem_iff.mpr (by simpa using hn)
    have hbound := norm_le_envelope_mul y (c * v) hone
    rw [norm_one] at hbound
    exact hsmall.not_ge hbound
  have hfactor : (1 - y * (c * v)) * (u : A) =
      algebraMap ℂ A z - (y + h) * c := by
    rw [sub_mul, one_mul, mul_assoc y, mul_assoc c, hvu, mul_one, hu, add_mul]
    abel
  exact spectrum.mem_iff.mp hz (hfactor ▸ hunit.mul u.isUnit)

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26462.main := by
  intro A _ _ _ _ _ y h
  have hforward := envelope_add_le y h
  have hback := envelope_add_le (y + h) (-h)
  simp only [add_neg_cancel_right, norm_neg] at hback
  exact abs_le.2 ⟨by linarith, by linarith⟩