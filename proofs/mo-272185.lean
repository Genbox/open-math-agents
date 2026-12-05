import OMAStatements.S_mo_272185

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  have hconj : (Uᴴ * Y * U)ᴴ * (Uᴴ * Y * U) = Uᴴ * ((Yᴴ * Y) * U) := by
    calc
      _ = Uᴴ * (Yᴴ * ((U * Uᴴ) * (Y * U))) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        noncomm_ring
      _ = _ := by simp [hU, Matrix.mul_assoc]
  rw [hconj]
  have h := Matrix.trace_mul_comm Uᴴ ((Yᴴ * Y) * U)
  simpa [Matrix.mul_assoc, hU] using h