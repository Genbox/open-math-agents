import OMAStatements.S_mo_164163
import Mathlib

open Matrix
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_164163.main := by
  intro n k m Q B hQ hB A D S
  have hQu : IsUnit Q := hQ.isUnit
  have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by simpa [Matrix.isUnit_iff_isUnit_det] using hQu)
  have hAD : A * D = 1 := by
    show blockDiagonal (fun _ : Fin k => Q) * blockDiagonal (fun _ : Fin k => Q⁻¹) = 1
    rw [← Matrix.blockDiagonal_mul]; simp only [hQQ]; exact Matrix.blockDiagonal_one
  have hDA : D * A = 1 := by
    show blockDiagonal (fun _ : Fin k => Q⁻¹) * blockDiagonal (fun _ : Fin k => Q) = 1
    rw [← Matrix.blockDiagonal_mul]
    have : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul _ (by simpa [Matrix.isUnit_iff_isUnit_det] using hQu)
    simp only [this]; exact Matrix.blockDiagonal_one
  have hQi : Q⁻¹.PosDef := hQ.inv
  have hDpos : D.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · exact (Matrix.isHermitian_blockDiagonal_iff).2 (fun _ => hQi.1)
    · intro x hx
      have key : star x ⬝ᵥ D *ᵥ x = ∑ l, star (fun j => x (j, l)) ⬝ᵥ (Q⁻¹ *ᵥ fun j => x (j, l)) := by
        simp only [D, dotProduct, mulVec, blockDiagonal_apply, Fintype.sum_prod_type]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.sum_comm]
        simp [star_trivial, Finset.mul_sum]
      rw [key]
      obtain ⟨⟨j, l⟩, hjl⟩ := Function.ne_iff.mp hx
      refine Finset.sum_pos' (fun l _ => hQi.posSemidef.dotProduct_mulVec_nonneg _) ⟨l, Finset.mem_univ _, ?_⟩
      apply hQi.dotProduct_mulVec_pos
      intro h0
      exact hjl (congrFun h0 j)
  refine ⟨?_, ?_, ?_⟩
  · have := hDpos.conjTranspose_mul_mul_same (B := Bᵀ) (by simpa using hB)
    simpa [S, Matrix.conjTranspose_transpose] using this
  · intro v
    have e : ∀ w, OMA.S_mo_164163.solveBlock Q w = D *ᵥ w := by
      intro w; ext ⟨i1, i2⟩
      simp only [OMA.S_mo_164163.solveBlock, D, Matrix.mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [e]
    simp only [S, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · have h1 : A * D * Bᵀ = Bᵀ := by rw [hAD, Matrix.one_mul]
    have h2 : B * D * A = B := by rw [Matrix.mul_assoc, hDA, Matrix.mul_one]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
    have e1 : A * (D * Bᵀ) + -0 = Bᵀ := by rw [← Matrix.mul_assoc, hAD, Matrix.one_mul]; simp
    have e2 : B * (D * Bᵀ) + -S = 0 := by
      simp [S, Matrix.mul_assoc]
    rw [e1, h2, e2]
