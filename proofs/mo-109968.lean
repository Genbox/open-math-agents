import OMAStatements.S_mo_109968
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_109968.main := by
  have h : (1:ℕ)+1 = 2 := by omega
  have key : ∀ n : ℕ, ∀ p : ℚ[X], p.natDegree = n →
      (p.Splits ↔ OMA.S_mo_109968.coefficientTest n p) := by
    intro n
    induction n with
    | zero =>
      intro p hp
      simp only [OMA.S_mo_109968.coefficientTest]
      exact ⟨fun _ => hp, fun h => Polynomial.Splits.of_natDegree_eq_zero h⟩
    | succ n ih =>
      intro p hp
      have hp0 : p ≠ 0 := by rintro rfl; simp at hp
      have hdeg : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp0, hp]; exact_mod_cast Nat.succ_ne_zero n
      simp only [OMA.S_mo_109968.coefficientTest]
      constructor
      · intro hs
        obtain ⟨r0, hr0⟩ := hs.exists_eval_eq_zero hdeg
        have hcand : ∃ r : ℚ, OMA.S_mo_109968.candidate p r ∧ p.eval r = 0 := by
          by_cases hc : p.coeff 0 = 0
          · refine ⟨0, ?_, ?_⟩
            · simp [OMA.S_mo_109968.candidate, hc]
            · simpa [Polynomial.coeff_zero_eq_eval_zero] using hc
          · refine ⟨r0, ?_, hr0⟩
            have haeval : aeval r0 p = 0 := by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hr0
            have hq := IsLocalization.integerNormalization_aeval_eq_zero (R := ℤ) (S := ℚ)
              (nonZeroDivisors ℤ) p (x := r0) haeval
            have h1 := num_dvd_of_is_root (A := ℤ) (K := ℚ) hq
            have h2 := den_dvd_of_is_root (A := ℤ) (K := ℚ) hq
            refine ?_
            simp only [OMA.S_mo_109968.candidate, hc, if_false]
            refine ⟨IsFractionRing.num ℤ r0, (IsFractionRing.den ℤ r0 : ℤ), h1, h2, ?_, ?_⟩
            · exact nonZeroDivisors.coe_ne_zero _
            · have := IsFractionRing.mk'_num_den' ℤ r0
              simpa using this.symm
        obtain ⟨r, _, hr⟩ := hcand
        refine ⟨r, ‹_›, hr, ?_⟩
        have hdvd : (X - C r) ∣ p := Polynomial.dvd_iff_isRoot.mpr hr
        obtain ⟨q, hq⟩ := hdvd
        have hmod : p /ₘ (X - C r) = q := by
          rw [hq]; exact Polynomial.mul_divByMonic_cancel_left q (Polynomial.monic_X_sub_C r)
        rw [hmod]
        have hqs : q.Splits := (Polynomial.splits_X_sub_C_mul_iff).mp (hq ▸ hs)
        have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hp0 hq
        have hqd : q.natDegree = n := by
          have := congrArg Polynomial.natDegree hq
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0, Polynomial.natDegree_X_sub_C] at this
          omega
        exact (ih q hqd).mp hqs
      · rintro ⟨r, _, hr, hrec⟩
        have hdvd : (X - C r) ∣ p := Polynomial.dvd_iff_isRoot.mpr hr
        obtain ⟨q, hq⟩ := hdvd
        have hmod : p /ₘ (X - C r) = q := by
          rw [hq]; exact Polynomial.mul_divByMonic_cancel_left q (Polynomial.monic_X_sub_C r)
        rw [hmod] at hrec
        have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hp0 hq
        have hqd : q.natDegree = n := by
          have := congrArg Polynomial.natDegree hq
          rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0, Polynomial.natDegree_X_sub_C] at this
          omega
        have := (ih q hqd).mpr hrec
        rw [hq]
        exact (Polynomial.splits_X_sub_C_mul_iff).mpr this
  intro p
  exact key p.natDegree p rfl
