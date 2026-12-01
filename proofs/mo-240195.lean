import OMAStatements.S_mo_240195

open Matrix
open scoped Kronecker

theorem OMA.solution : type_of% @OMA.S_mo_240195.main := by
  intro n m U V hU hU' hV hV'
  constructor
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU', hV', one_kronecker_one]