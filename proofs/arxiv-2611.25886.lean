import OMAStatements.S_arxiv_2611_25886

open Polynomial IsLocalization
open scoped nonZeroDivisors

private theorem normalizeFactor (f : ℤ[X]) (g h : ℚ[X])
    (hg : g ≠ 0) (hf : f.map (algebraMap ℤ ℚ) = g * h) :
    ∃ a : ℚ, a ≠ 0 ∧ ∃ u v : ℤ[X],
      u.map (algebraMap ℤ ℚ) = C a * g ∧
      v.map (algebraMap ℤ ℚ) = C a⁻¹ * h ∧ f = u * v := by
  let p : ℤ[X] := integerNormalization ℤ⁰ g
  obtain ⟨c, hc, hcp⟩ := integerNormalization_spec ℤ⁰ g
  have hc₀ : algebraMap ℤ ℚ c ≠ 0 :=
    (IsFractionRing.injective ℤ ℚ).ne (nonZeroDivisors.ne_zero hc)
  have hp : p ≠ 0 := fun hz => hg (IsFractionRing.integerNormalization_eq_zero_iff.mp hz)
  have hd : algebraMap ℤ ℚ p.content ≠ 0 :=
    (IsFractionRing.injective ℤ ℚ).ne (mt content_eq_zero_iff.mp hp)
  let a := (algebraMap ℤ ℚ c) / (algebraMap ℤ ℚ p.content)
  have ha : a ≠ 0 := div_ne_zero hc₀ hd
  let u := p.primPart
  have hu₀ : u.IsPrimitive := p.isPrimitive_primPart
  have hu : u.map (algebraMap ℤ ℚ) = C a * g := by
    have hnorm : p.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ c) * g := by
      change p.map (algebraMap ℤ ℚ) = c • g at hcp
      rw [Algebra.smul_def, IsScalarTower.algebraMap_eq ℤ ℚ ℚ[X],
        RingHom.comp_apply, Polynomial.algebraMap_eq] at hcp
      exact hcp
    have e := congrArg (Polynomial.map (algebraMap ℤ ℚ)) p.eq_C_content_mul_primPart
    rw [hnorm, Polynomial.map_mul, map_C] at e
    apply mul_left_cancel₀ (mt C_eq_zero.mp hd)
    calc
      C (algebraMap ℤ ℚ p.content) * u.map (algebraMap ℤ ℚ)
          = C (algebraMap ℤ ℚ c) * g := e.symm
      _ = C (algebraMap ℤ ℚ p.content) * (C a * g) := by
        rw [← mul_assoc, ← C_mul]
        congr 2
        change algebraMap ℤ ℚ c = algebraMap ℤ ℚ p.content *
          (algebraMap ℤ ℚ c / algebraMap ℤ ℚ p.content)
        rw [mul_comm, div_mul_cancel₀ _ hd]
  have hmul : u.map (algebraMap ℤ ℚ) * (C a⁻¹ * h) = f.map (algebraMap ℤ ℚ) := by
    rw [hu, hf, mul_mul_mul_comm, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
  obtain ⟨v, hv⟩ := hu₀.map_mul_mem_lifts_iff.mp ⟨f, hmul.symm⟩
  change v.map (algebraMap ℤ ℚ) = C a⁻¹ * h at hv
  refine ⟨a, ha, u, v, hu, hv, ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
  rw [Polynomial.map_mul, hv, hmul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25886.main := by
  intro f g h hf
  by_cases hg : g = 0
  · by_cases hh : h = 0
    · have hzero : f = 0 := by
        apply Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ)
        rw [hf, hg, zero_mul, Polynomial.map_zero]
      exact ⟨1, one_ne_zero, 0, 0, by simp [hg], by simp [hh], by simp [hzero]⟩
    · obtain ⟨a, ha, u, v, hu, hv, huv⟩ := normalizeFactor f h g hh (by rw [hf, mul_comm])
      exact ⟨a⁻¹, inv_ne_zero ha, v, u, hv, by simpa using hu, by simpa [mul_comm] using huv⟩
  · exact normalizeFactor f g h hg hf