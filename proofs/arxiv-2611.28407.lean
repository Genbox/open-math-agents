import OMAStatements.S_arxiv_2611_28407
import Mathlib

open OMA.S_arxiv_2611_28407

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_28407.main := by
  intro d hd
  have hm0 : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have hlast : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro m
    let I := Finset.range d
    let f (s : ℕ) : ℤ :=
      ((d - 1).choose s : ℤ) * (Nat.stirlingSecond s 1 : ℤ) * (m - 1) ^ (d - 1 - s)
    let g (s : ℕ) : ℤ := ((d - 1).choose s : ℤ) * (m - 1) ^ (d - 1 - s)
    have hsum : (∑ s ∈ I, g s) = m ^ (d - 1) := by
      have he := add_pow (1 : ℤ) (m - 1) (d - 1)
      rw [show d - 1 + 1 = d by omega, show 1 + (m - 1) = m by ring] at he
      simpa [I, g, mul_comm] using he.symm
    have he : (∑ s ∈ I.erase 0, f s) = ∑ s ∈ I.erase 0, g s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs0 := (Finset.mem_erase.mp hs).1
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      simp [f, g, Nat.stirlingSecond_one_right]
    have hf := Finset.sum_erase_add I f hm0
    have hg := Finset.sum_erase_add I g hm0
    rw [he] at hf
    have hzero : f 0 = 0 := by simp [f, Nat.stirlingSecond_zero_succ]
    have hfirst : g 0 = (m - 1) ^ (d - 1) := by simp [g]
    rw [hzero, add_zero] at hf
    rw [hfirst, hsum] at hg
    have hb : stirlingFactor d 1 m = m ^ (d - 1) - (m - 1) ^ (d - 1) := by
      change (∑ s ∈ I, f s) = _
      linarith
    simp [boundaryCoefficient, hb]
  · intro m
    have hlastOnly : stirlingFactor d (d - 1) m = 1 := by
      unfold stirlingFactor
      rw [Finset.sum_eq_single_of_mem (d - 1) hlast]
      · simp [Nat.stirlingSecond_self]
      · intro s hs hne
        have hslt := Finset.mem_range.mp hs
        have hzero := Nat.stirlingSecond_eq_zero_of_lt (show s < d - 1 by omega)
        simp [hzero]
    rw [boundaryCoefficient, hlastOnly, mul_one, show d - 1 - 1 = d - 2 by omega]
    have hcast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Int.ofNat_sub (by omega)
    rw [hcast]
    congr 1
    ring
  · intro j _ _
    have hlastOnly : stirlingFactor d j 1 = (Nat.stirlingSecond (d - 1) j : ℤ) := by
      unfold stirlingFactor
      rw [Finset.sum_eq_single_of_mem (d - 1) hlast]
      · simp
      · intro s hs hne
        have hslt := Finset.mem_range.mp hs
        simp [show d - 1 - s ≠ 0 by omega]
    rw [boundaryCoefficient, hlastOnly]
    have hprod : (∏ a ∈ Finset.range (j - 1), ((1 : ℤ) + a) ^ d) =
        ((j - 1).factorial : ℤ) ^ d := by
      rw [Finset.prod_pow]
      congr 1
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro a _
      push_cast
      ring
    rw [hprod, show (1 : ℤ) + j - 1 = j by ring]