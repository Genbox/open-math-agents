import OMAStatements.S_arxiv_2611_27591
import Mathlib

open scoped ComplexOrder Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27591.main := by
  intro n M hH hdet hA
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have hB : Bᴴ = M.toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun hH (Sum.inr i)) (Sum.inl j)
  have hM : Matrix.fromBlocks A B Bᴴ D = M := by
    rw [hB]
    exact Matrix.fromBlocks_toBlocks M
  change A.PosDef at hA
  have hdetA := hA.det_pos
  letI := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr (ne_of_gt hdetA))
  let S := D - Bᴴ * A⁻¹ * B
  have hprod : M.det = A.det * S.det := by
    rw [← hM, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  have ⟨hAr, hAi⟩ := Complex.pos_iff.mp hdetA
  have ⟨hMr, hMi⟩ := Complex.pos_iff.mp hdet
  rw [hprod, Complex.mul_re, ← hAi, zero_mul, sub_zero] at hMr
  rw [hprod, Complex.mul_im, ← hAi, zero_mul, add_zero] at hMi
  have hSr : 0 < S.det.re := pos_of_mul_pos_right hMr (le_of_lt hAr)
  have hSi : 0 = S.det.im := by
    rcases mul_eq_zero.mp hMi.symm with h | h
    · exact (hAr.ne' h).elim
    · exact h.symm
  have hp : 0 < S.det := Complex.pos_iff.mpr ⟨hSr, hSi⟩
  have hdiag : S = Matrix.diagonal (fun _ : Unit => S.det) := by
    ext i j
    cases i
    cases j
    simp [Matrix.det_unique]
  have hS : S.PosSemidef := by
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal (fun _ => le_of_lt hp)
  have hPSD : M.PosSemidef := hM ▸ (Matrix.PosDef.fromBlocks₁₁ B D hA).mpr hS
  exact hPSD.posDef_iff_det_ne_zero.mpr (ne_of_gt hdet)