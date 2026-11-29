import OMAStatements.S_arxiv_2611_24594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_24594.main := by
  intro R _ _ a u hu
  have h : u*u = 0 := by simpa [pow_two] using hu
  have hz (z : R) : u * (u * z) = 0 := by rw [← mul_assoc, h, zero_mul]
  dsimp
  constructor
  · noncomm_ring [h, hz]
  constructor
  · noncomm_ring [h, hz]
  · noncomm_ring [h, hz]