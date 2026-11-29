import OMAStatements.S_arxiv_2611_30551
import Mathlib

open OMA.S_arxiv_2611_30551

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_30551.main := by
  intro q _ _ _ n C lo hi hbound hstrict
  intro u hu hu0 v hv hsupport
  by_contra! hn
  have hnonzero (c : q) : v - c • u ≠ 0 :=
    fun hz => hn c (sub_eq_zero.mp hz)
  have hlo : Fintype.card q * lo ≤ ∑ c : q, weight (v - c • u) := by
    calc
      Fintype.card q * lo = ∑ _c : q, lo := by simp
      _ ≤ ∑ c : q, weight (v - c • u) := by
        apply Finset.sum_le_sum
        intro c _
        exact (hbound _ (C.sub_mem hv (C.smul_mem c hu)) (hnonzero c)).1
  have hcoord (i : Fin n) :
      (∑ c : q, if v i - c * u i ≠ 0 then 1 else 0) =
        if u i ≠ 0 then Fintype.card q - 1 else 0 := by
    by_cases hui : u i = 0
    · simp [hui, hsupport i hui]
    · rw [if_pos hui]
      have hz (c : q) : v i - c * u i = 0 ↔ c = v i / u i := by
        rw [sub_eq_zero, eq_comm (a := v i), eq_div_iff hui]
      have ht : Finset.univ.filter (fun c : q => c ≠ v i / u i) =
          (Finset.univ : Finset q).erase (v i / u i) := by
        ext c
        simp
      have hf (c : q) : (v i - c * u i ≠ 0) ↔ c ≠ v i / u i := not_congr (hz c)
      simp_rw [hf]
      rw [← Finset.sum_filter, ht]
      simp
  have heq : (∑ c : q, weight (v - c • u)) =
      (Fintype.card q - 1) * weight u := by
    simp only [weight, Finset.card_filter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [hcoord]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp_all
  rw [heq] at hlo
  exact (not_lt_of_ge (hlo.trans (Nat.mul_le_mul_left _ (hbound u hu hu0).2))) hstrict