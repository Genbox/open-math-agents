import OMAStatements.S_mo_405261
import Mathlib

open OMA.S_mo_405261

namespace AM33_405261

lemma sum_eq (n : ℕ) (hn : 2 ≤ n) :
    2 * ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), k = n * Nat.totient n := by
  have h1 : ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), k =
      ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), (n - k) := by
    apply Finset.sum_nbij' (fun k => n - k) (fun k => n - k)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hk0 : k ≠ 0 := by
        rintro rfl; simp at hk; omega
      refine ⟨by omega, ?_⟩
      rw [Nat.coprime_self_sub_right hk.1.le]; exact hk.2
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hk0 : k ≠ 0 := by
        rintro rfl; simp at hk; omega
      refine ⟨by omega, ?_⟩
      rw [Nat.coprime_self_sub_right hk.1.le]; exact hk.2
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hk0 : k ≠ 0 := by
        rintro rfl; simp at hk; omega
      omega
  have h2 : ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), (k + (n - k)) =
      ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), n := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    omega
  rw [Finset.sum_add_distrib, ← h1, Finset.sum_const, smul_eq_mul] at h2
  rw [Nat.totient_eq_card_coprime]
  linarith

lemma Icc_eq (n : ℕ) (hn : 2 ≤ n) :
    (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n) =
      (Finset.range n).filter (fun k => Nat.Coprime n k) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h3.symm⟩
    rcases h2.lt_or_eq with h | h
    · exact h
    · subst h
      rw [Nat.coprime_self] at h3; omega
  · rintro ⟨h1, h3⟩
    refine ⟨⟨?_, h1.le⟩, h3.symm⟩
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; rw [Nat.coprime_zero_right] at h3; omega
    · exact h

end AM33_405261

theorem OMA.solution : type_of% @OMA.S_mo_405261.main := by
  have hint : (∫ x in (0 : ℝ)..1, (fun x : ℝ => x) x) = 1 / 2 := by
    simp [integral_id]
  rw [hint]
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hphi : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have := AM33_405261.sum_eq n hn
  have hc : ((2 * ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), k : ℕ) : ℝ) =
      ((n * Nat.totient n : ℕ) : ℝ) := by rw [this]
  push_cast at hc
  simp only [AM33_405261.Icc_eq n hn]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  field_simp
  push_cast
  linarith
