import OMAStatements.S_arxiv_2610_15468
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15468.main := by
  intro start finish a k B hsf hB ha hk hrec t hst htf
  let b : ℕ → ℝ := fun j => B + ∑ i ∈ Ico start j, k i * a i
  have hbound : ∀ j, start ≤ j → j ≤ finish →
      b j ≤ B * ∏ i ∈ Ico start j, (1 + k i) := by
    intro j hsj
    induction j, hsj using Nat.le_induction with
    | base =>
      intro hj
      simp [b]
    | succ j hsj ih =>
      intro hj
      have hjf : j ≤ finish := by omega
      have haj : a j ≤ b j := hrec j hsj hjf
      have hbnonneg : 0 ≤ b j := le_trans (ha j) haj
      have hstep : b (j+1) ≤ b j * (1+k j) := by
        simp only [b, Finset.sum_Ico_succ_top hsj]
        nlinarith [mul_nonneg (hk j) (sub_nonneg.mpr haj)]
      calc
        b (j+1) ≤ b j * (1+k j) := hstep
        _ ≤ (B * ∏ i ∈ Ico start j, (1+k i)) * (1+k j) :=
          mul_le_mul_of_nonneg_right (ih hjf) (by linarith [hk j])
        _ = B * ∏ i ∈ Ico start (j+1), (1+k i) := by
          rw [Finset.prod_Ico_succ_top hsj]
          ring
  constructor
  · exact le_trans (hrec t hst htf) (hbound t hst htf)
  · apply mul_le_mul_of_nonneg_left _ hB
    calc
      (∏ i ∈ Ico start t, (1 + k i)) ≤ ∏ i ∈ Ico start t, Real.exp (k i) := by
        apply Finset.prod_le_prod
        · intro i hi; linarith [hk i]
        · intro i hi; simpa [add_comm] using Real.add_one_le_exp (k i)
      _ = Real.exp (∑ i ∈ Ico start t, k i) := by rw [Real.exp_sum]