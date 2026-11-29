import OMAStatements.S_arxiv_2610_24667
import Mathlib

open OMA.S_arxiv_2610_24667

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_24667.main := by
  intro t ht n
  have h : t ≠ 0 := by linarith
  have hp : t ^ n * (-t⁻¹) ^ n = (-1 : ℝ) ^ n := by
    rw [← mul_pow]
    simp [h]
  constructor
  · dsimp [w1, w2]
    nlinarith [hp]
  · simp only [w1, w2, mul_comm 2 n, pow_mul]
    ring