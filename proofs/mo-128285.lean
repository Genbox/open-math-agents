import OMAStatements.S_mo_128285
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_128285.main := by
  intro ι _ M v r w hM hv hr hMv hw0 hw0pos hrec
  have hw : ∀ n i, 0 ≤ w n i := by
    intro n
    induction n with
    | zero => exact hw0
    | succ n ih =>
      intro i
      rw [hrec n]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (ih j) (hM j i))
  have h1 : ∀ n, w n ⬝ᵥ v = r ^ n * (w 0 ⬝ᵥ v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hrec n, ← Matrix.dotProduct_mulVec, hMv, dotProduct_smul, ih, smul_eq_mul]
      ring
  refine ⟨h1, ?_⟩
  obtain ⟨i₀, hi₀⟩ := hw0pos
  haveI : Nonempty ι := ⟨i₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_min v
  obtain ⟨z, hz⟩ := Finite.exists_max v
  have hP : 0 < w 0 ⬝ᵥ v := by
    unfold dotProduct
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hw 0 i) (hv i).le)
      ⟨i₀, Finset.mem_univ _, mul_pos hi₀ (hv i₀)⟩
  refine ⟨(w 0 ⬝ᵥ v) / v z, (w 0 ⬝ᵥ v) / v a, div_pos hP (hv z), div_pos hP (hv a), ?_⟩
  intro n
  have hrn : 0 < r ^ n := pow_pos hr n
  have e := h1 n
  constructor
  · have : r ^ n * (w 0 ⬝ᵥ v) ≤ v z * ∑ i, w n i := by
      rw [← e, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by nlinarith [hw n i, hz i])
    rw [div_mul_eq_mul_div, div_le_iff₀ (hv z)]
    nlinarith
  · have : v a * ∑ i, w n i ≤ r ^ n * (w 0 ⬝ᵥ v) := by
      rw [← e, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => by nlinarith [hw n i, ha i])
    rw [div_mul_eq_mul_div, le_div_iff₀ (hv a)]
    nlinarith
