import OMAStatements.S_mo_272730

open OMA.S_mo_272730

theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  constructor
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [cusp] <;> fun_prop
  constructor
  · intro hf
    let L : ℝ → Fin 4 → ℝ := fun t => ![t, 0, 0, 0]
    have hL : DifferentiableAt ℝ L 0 := by
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i <;> simp [L] <;> fun_prop
    have hL0 : L 0 = 0 := by
      funext i
      fin_cases i <;> simp [L]
    have hf' : DifferentiableAt ℝ cusp (L 0) := by rw [hL0]; exact hf
    have hcomp : DifferentiableAt ℝ (fun t => cusp (L t)) 0 := hf'.comp 0 hL
    have hproj : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 0) (cusp (L 0)) := by fun_prop
    have h := hproj.comp 0 hcomp
    have heq : (fun t : ℝ => (cusp (L t)) 0) = (abs : ℝ → ℝ) := by
      funext t
      simp [cusp, L]
    change DifferentiableAt ℝ (fun t : ℝ => (cusp (L t)) 0) 0 at h
    rw [heq] at h
    exact not_differentiableAt_abs_zero h
  · intro x hx
    have hd : DifferentiableAt ℝ cusp x := by
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i
      · have hp : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 0) x := by fun_prop
        simpa [cusp] using hp.abs hx
      all_goals simp [cusp]
    refine ⟨hd, ?_⟩
    have hz : ∀ v : Fin 4 → ℝ, (fderiv ℝ cusp x v) 1 = 0 := by
      intro v
      have h := congrArg (fun F : (Fin 4 → ℝ) →L[ℝ] ℝ => F v) (fderiv_apply hd (1 : Fin 4))
      simpa [cusp] using h.symm
    apply Matrix.det_eq_zero_of_row_eq_zero 1
    intro j
    simpa [LinearMap.toMatrix_apply, Pi.basisFun_repr] using hz ((Pi.basisFun ℝ (Fin 4)) j)