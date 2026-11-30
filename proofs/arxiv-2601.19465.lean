import OMAStatements.S_arxiv_2601_19465
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_19465.main := by
  intro n p
  have htail : ∀ i ∈ Finset.Icc 1 n,
      (∑ j ∈ Finset.Icc i n, j ^ p) =
        ∑ j ∈ Finset.Icc 1 n, if i ≤ j then j ^ p else 0 := by
    intro i hi
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hi1 := (Finset.mem_Icc.mp hi).1
      omega
    · intros
      rfl
  have hsum : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc i n, j ^ p) =
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, if i ≤ j then j ^ p else 0 := by
    apply Finset.sum_congr rfl
    exact htail
  rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.sum_filter]
  have hset : (Finset.Icc 1 n).filter (fun i => i ≤ j) = Finset.Icc 1 j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hjn := (Finset.mem_Icc.mp hj).2
    omega
  rw [hset]
  simp [pow_succ, mul_comm]