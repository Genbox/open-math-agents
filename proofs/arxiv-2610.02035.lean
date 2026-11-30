import OMAStatements.S_arxiv_2610_02035
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_02035.main := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro u hu
    have ha : 0 < u j ∧ u j ≤ 1 := hu j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, 0 < u i ∧ u i ≤ 1 := by
      intro i hi
      exact hu i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 < ∏ i ∈ s, u i := Finset.prod_pos (fun i hi => (hs i hi).1)
    have hP1 : (∏ i ∈ s, u i) ≤ 1 := Finset.prod_le_one (fun i hi => (hs i hi).1.le) (fun i hi => (hs i hi).2)
    have hAP : u j * (∏ i ∈ s, u i) ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) hP0.le]
    have hfac : 0 ≤ (1-u j)*(1-(∏ i ∈ s, u i))*(1-u j*(∏ i ∈ s, u i)) := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hP1)) (sub_nonneg.mpr hAP)
    have hi := ih u hs
    have him := mul_le_mul_of_nonneg_left hi ha.1.le
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    have he : (u j * ∏ i ∈ s, u i) * ((u j)⁻¹-u j + ∑ i ∈ s, ((u i)⁻¹-u i)) =
        u j * ((∏ i ∈ s, u i) * (∑ i ∈ s, ((u i)⁻¹-u i))) +
          (∏ i ∈ s, u i)*(1-(u j)^2) := by
      have hterm : u j * ((u j)⁻¹-u j) = 1 - (u j)^2 := by
        rw [mul_sub, mul_inv_cancel₀ (ne_of_gt ha.1)]
        ring
      calc
        _ = u j * ((∏ i ∈ s, u i) * (∑ i ∈ s, ((u i)⁻¹-u i))) +
              (∏ i ∈ s, u i) * (u j * ((u j)⁻¹-u j)) := by ring
        _ = _ := by rw [hterm]
    rw [he]
    nlinarith