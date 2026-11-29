import OMAStatements.S_arxiv_2611_24751
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_24751

private theorem increasing {d : ℤ} {b : ℤ → ℤ} (h : Unimodal d b) :
    StrictMonoOn b (Set.Icc 0 (d / 2)) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
  intro i _ hi his
  have hi' : 0 ≤ i := hi.1
  have his' : i + 1 ≤ d / 2 := his.2
  change b i < b (i + 1)
  simpa using h.increases (i + 1) (by omega) (by omega)

private theorem inward {d : ℤ} {b : ℤ → ℤ} (h : Unimodal d b)
    {i k : ℤ} (hi : 0 ≤ i) (hid : i ≤ d) (hki : k < i) (hkd : k < d - i) :
    b k < b i := by
  let u := min i (d - i)
  have hu : 0 ≤ u ∧ 2 * u ≤ d := by dsimp [u]; omega
  have hbu : b i = b u := by
    by_cases hle : i ≤ d - i
    · simp [u, min_eq_left hle]
    · exact (h.symmetric i).symm.trans (by simp [u, min_eq_right (by omega : d - i ≤ i)])
  have hu' : u ∈ Set.Icc 0 (d / 2) := ⟨hu.1, by omega⟩
  rw [hbu]
  by_cases hk : 0 ≤ k
  · exact increasing h ⟨hk, by dsimp [u] at hu ⊢; omega⟩ hu' (by dsimp [u]; omega)
  · rw [h.outside k (Or.inl (by omega))]
    exact h.positive.trans_le ((increasing h).monotoneOn
      ⟨le_rfl, by omega⟩ hu' hu.1)

private theorem windowDifference (m : ℕ) (b : ℤ → ℤ) (i : ℤ) :
    qProduct m b i - qProduct m b (i - 1) = b i - b (i - m - 1) := by
  unfold qProduct
  rw [Finset.sum_range_succ' (fun j : ℕ => b (i - j)) m,
    Finset.sum_range_succ (fun j : ℕ => b (i - 1 - j)) m]
  have h : (∑ j ∈ Finset.range m, b (i - (↑(j + 1) : ℤ))) =
      ∑ j ∈ Finset.range m, b (i - 1 - (j : ℤ)) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    omega
  rw [h]
  simp only [Nat.cast_zero, sub_zero]
  rw [show i - 1 - (m : ℤ) = i - m - 1 by omega]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_24751.main := by
  intro d b h
  constructor
  · intro m hm hmd
    constructor
    · intro i hi
      unfold qProduct
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact h.outside _ (by omega)
    · intro i
      unfold qProduct
      rw [← Finset.sum_range_reflect (fun j : ℕ => b (i - j)) (m + 1)]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show (d : ℤ) + m - i - j = (d : ℤ) - (i - ((m + 1 - 1 - j : ℕ) : ℤ))
        by omega, h.symmetric]
    · unfold qProduct
      rw [Finset.sum_range_succ' (fun j : ℕ => b (0 - j)) m]
      have hz : (∑ j ∈ Finset.range m, b (0 - (↑(j + 1) : ℤ))) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact h.outside _ (Or.inl (by omega))
      rw [hz]
      simpa using h.positive
    · intro i hi hid
      apply sub_pos.mp
      rw [windowDifference]
      exact sub_pos.mpr (inward h (by omega) (by omega) (by omega) (by omega))
  · intro t j ht htd hj hjd
    exact sub_pos.mpr (inward h hj (by omega) (by omega) (by omega))