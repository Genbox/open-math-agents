import OMAStatements.S_mo_460581
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h
  dsimp
  have h1 := congrArg (fun z : ℝ => a^2*z) h
  have h2 := congrArg (fun z : ℝ => b^2*z) h
  have h3 := congrArg (fun z : ℝ => (a*b)*z) h
  have hp : (!![a^2,a*b; a*b,b^2] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![a^2,a*b; a*b,b^2] = !![a^2,a*b; a*b,b^2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  constructor
  · rw [hp, hp, sub_self]
  · intro v
    simp [Fin.sum_univ_two]
    nlinarith [sq_nonneg (a * v 0 + b * v 1)]