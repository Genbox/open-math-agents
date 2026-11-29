import OMAStatements.S_arxiv_2611_29397
import Mathlib

open OMA.S_arxiv_2611_29397

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29397.main := by
  intro k hk s t ht
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn : (k : ℝ) ≠ 0 := ne_of_gt hk0
  have hadd : ((s + t : ℤ) : ℝ) / k = (s : ℝ) / k + (t : ℝ) / k := by
    push_cast
    ring
  have hshift : ((s + (k : ℤ) : ℤ) : ℝ) / k = (s : ℝ) / k + 1 := by
    push_cast
    field_simp
  have hupper := Int.ceil_add_le ((s : ℝ) / k) ((t : ℝ) / k)
  have hmono : kernel k s ≤ kernel k (s + t) := by
    unfold kernel
    apply Int.ceil_mono
    rw [hadd]
    have : (0 : ℝ) ≤ (t : ℝ) / k := div_nonneg (by exact_mod_cast ht) hk0.le
    linarith
  constructor
  · unfold kernel
    rw [hshift, Int.ceil_add_one]
  constructor
  · unfold kernel
    rw [hadd]
    omega
  · intro htk
    have hreal : (t : ℝ) / k ≤ 1 := (div_le_one hk0).2 (by exact_mod_cast htk)
    have hceil : kernel k t ≤ 1 := by
      unfold kernel
      simpa using Int.ceil_mono hreal
    unfold kernel at hmono ⊢
    rw [hadd] at hmono ⊢
    unfold kernel at hceil
    omega