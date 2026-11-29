import OMAStatements.S_arxiv_2610_39769
import Mathlib

open OMA.S_arxiv_2610_39769

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_39769.main := by
  intro A instR instA φ hφ a b z
  have hz : φ (algebraMap ℂ A z) = z := by
    have h : algebraMap ℂ A z = z • (1 : A) := by simp [Algebra.smul_def]
    rw [h, map_smul, hφ]
    simp
  have hza (x : A) : φ (algebraMap ℂ A z * x) = z * φ x := by
    rw [← Algebra.smul_def, map_smul]
    rfl
  have haz (x : A) : φ (x * algebraMap ℂ A z) = z * φ x := by
    rw [← (Algebra.commutes z x), hza]
  have hsmul : (z • a) * (z • a) = (z * z) • (a * a) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  constructor
  · simp only [defect, add_mul, mul_add, map_add, hz, hza, haz]
    ring
  constructor
  · rw [defect, hsmul, map_smul, map_smul, defect]
    simp only [smul_eq_mul]
    ring
  · simp only [defect, add_mul, mul_add, map_add]
    ring