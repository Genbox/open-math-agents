import OMAStatements.S_mo_348654

open OMA.S_mo_348654

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  have hcont : ∀ a : ℝ, Continuous (fun t : ℝ => axisRotation (t * a)) := by
    intro a
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [axisRotation] <;> fun_prop
  refine ⟨hcont α, hcont β, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [axisRotation, Matrix.one_apply]
  · intro t
    have htrig := Real.sin_sq_add_cos_sq (t * α)
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
        nlinarith [htrig]
    constructor
    · simp [axisRotation, Matrix.det_fin_three]
      nlinarith [htrig]
    have htrigβ := Real.sin_sq_add_cos_sq (t * β)
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
        nlinarith [htrigβ]
    constructor
    · simp [axisRotation, Matrix.det_fin_three]
      nlinarith [htrigβ]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring