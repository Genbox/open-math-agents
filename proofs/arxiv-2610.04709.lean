import OMAStatements.S_arxiv_2610_04709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04709.main := by
  intro R _ r m s
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) h
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
    exact ⟨h00, h11, eq_neg_of_add_eq_zero_left h01⟩
  · rintro ⟨h1, h2, h3⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3]