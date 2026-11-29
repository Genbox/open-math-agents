import OMAStatements.S_arxiv_2608_09136
import Mathlib
open scoped Quaternion

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09136.main := by
  intro R _ htwo P Q
  constructor
  · intro h
    have hI := congrArg (fun q : ℍ[R] => q.imI) h
    have hJ := congrArg (fun q : ℍ[R] => q.imJ) h
    have hK := congrArg (fun q : ℍ[R] => q.imK) h
    simp only [Quaternion.imI_mul] at hI
    simp only [Quaternion.imJ_mul] at hJ
    simp only [Quaternion.imK_mul] at hK
    have a : (2:R)*(P.imJ*Q.imK-P.imK*Q.imJ)=0 := by linear_combination hI
    have b : (2:R)*(P.imK*Q.imI-P.imI*Q.imK)=0 := by linear_combination hJ
    have c : (2:R)*(P.imI*Q.imJ-P.imJ*Q.imI)=0 := by linear_combination hK
    have aa : P.imJ*Q.imK-P.imK*Q.imJ = 0 := htwo.mul_left_cancel (by simpa using a)
    have bb : P.imK*Q.imI-P.imI*Q.imK = 0 := htwo.mul_left_cancel (by simpa using b)
    have cc : P.imI*Q.imJ-P.imJ*Q.imI = 0 := htwo.mul_left_cancel (by simpa using c)
    exact ⟨sub_eq_zero.mp aa, sub_eq_zero.mp bb, sub_eq_zero.mp cc⟩
  · rintro ⟨hi,hj,hk⟩
    apply QuaternionAlgebra.ext
    · simp only [Quaternion.re_mul]; ring
    · simp only [Quaternion.imI_mul]; linear_combination 2*hi
    · simp only [Quaternion.imJ_mul]; linear_combination 2*hj
    · simp only [Quaternion.imK_mul]; linear_combination 2*hk