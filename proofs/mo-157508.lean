import OMAStatements.S_mo_157508
import Mathlib
open OMA.S_mo_157508 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_157508.main := by
  intro n A eig v hA hneg hv hAv x t hx
  have key : ∀ i, HasDerivAt (fun s => scaledProfile eig v x s i)
      (∑ j, mixingRate A v i j *
          (scaledProfile eig v x t j - scaledProfile eig v x t i)) t := by
    intro i
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-eig * s)) (Real.exp (-eig * t) * (-eig)) t := by
      have := ((hasDerivAt_id t).const_mul (-eig)).exp
      simpa using this
    have h2 := (h1.mul (hx i)).div_const (v i)
    have e1 : (fun s => scaledProfile eig v x s i) = fun s => Real.exp (-eig * s) * x s i / v i := by
      funext s; rfl
    rw [e1]
    refine HasDerivAt.congr_deriv h2 ?_
    have hvi : v i ≠ 0 := (hv i).ne'
    have hAvi : (A *ᵥ v) i = eig * v i := by rw [hAv]; simp
    have hs : ∑ j, A i j * v j = eig * v i := by simpa [Matrix.mulVec, dotProduct] using hAvi
    have hx' : (A *ᵥ x t) i = ∑ j, A i j * x t j := by simp [Matrix.mulVec, dotProduct]
    simp only [mixingRate, scaledProfile]
    rw [hx']
    have hvj : ∀ j, v j ≠ 0 := fun j => (hv j).ne'
    have : ∀ j, A i j * v j / v i * (Real.exp (-eig * t) * x t j / v j - Real.exp (-eig * t) * x t i / v i)
        = Real.exp (-eig * t) / v i * (A i j * x t j) - Real.exp (-eig * t) * x t i / v i ^ 2 * (A i j * v j) := by
      intro j; have := hvj j; field_simp
    rw [Finset.sum_congr rfl (fun j _ => this j)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
    field_simp
    ring
  refine ⟨key, ?_, ?_⟩
  · intro i hi
    rw [(key i).deriv]
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : j = i
    · subst hij; simp
    · have h0 : 0 ≤ mixingRate A v i j := by
        unfold mixingRate
        have := hA i j (Ne.symm hij)
        have := hv j; have := hv i
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos h0 (by linarith [hi j])
  · intro i hi
    rw [(key i).deriv]
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : j = i
    · subst hij; simp
    · have h0 : 0 ≤ mixingRate A v i j := by
        unfold mixingRate
        have := hA i j (Ne.symm hij)
        have := hv j; have := hv i
        positivity
      exact mul_nonneg h0 (by linarith [hi j])
