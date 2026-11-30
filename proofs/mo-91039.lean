import OMAStatements.S_mo_91039
import Mathlib

namespace OMA.P91039

open Finset

lemma key (n t : ℕ) (ht : 0 < t) (h2 : 2 * t ≤ n) :
    (∑ i ∈ range (t + 1), (n.choose i : ℝ)) ≤
      Real.exp ((n : ℝ) * Real.binEntropy ((t : ℝ) / n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have htn : (t : ℝ) < n := by exact_mod_cast (by omega : t < n)
  set p : ℝ := (t : ℝ) / n with hp
  have hp0 : 0 < p := div_pos (by exact_mod_cast ht) hn
  have hp1 : p < 1 := (div_lt_one hn).2 htn
  have hp2 : p ≤ 1 - p := by
    rw [hp, div_le_iff₀ hn]
    have : (2 * t : ℝ) ≤ n := by exact_mod_cast h2
    have e : (1 - (t:ℝ) / n) * n = n - t := by field_simp
    rw [e]; linarith
  have hq1 : 0 < 1 - p := by linarith
  set q : ℝ := p ^ t * (1 - p) ^ (n - t) with hq
  have hqpos : 0 < q := by positivity
  -- exp(-n h(p)) = q
  have hexp : Real.exp (-((n : ℝ) * Real.binEntropy p)) = q := by
    have hnp : (n : ℝ) * p = t := by rw [hp]; field_simp
    have hn1 : (n : ℝ) * (1 - p) = ((n - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; linarith
    have : -((n : ℝ) * Real.binEntropy p) =
        (t : ℝ) * Real.log p + ((n - t : ℕ) : ℝ) * Real.log (1 - p) := by
      unfold Real.binEntropy
      rw [Real.log_inv, Real.log_inv, ← hnp, ← hn1]; ring
    rw [this, Real.exp_add, mul_comm (t:ℝ), mul_comm ((n - t : ℕ) : ℝ), Real.exp_mul,
      Real.exp_mul, Real.exp_log hp0, Real.exp_log hq1, Real.rpow_natCast, Real.rpow_natCast]
  -- main estimate S * q ≤ 1
  have hterm : ∀ i ∈ range (t + 1), (n.choose i : ℝ) * q ≤
      (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) := by
    intro i hi
    have hit : i ≤ t := by simpa [Nat.lt_succ_iff] using hi
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have e1 : p ^ t = p ^ i * p ^ (t - i) := by rw [← pow_add]; congr 1; omega
    have e2 : (1 - p) ^ (n - i) = (1 - p) ^ (t - i) * (1 - p) ^ (n - t) := by
      rw [← pow_add]; congr 1; omega
    rw [hq, e1, e2]
    have : p ^ (t - i) ≤ (1 - p) ^ (t - i) := pow_le_pow_left₀ hp0.le hp2 _
    have h3 : 0 < p ^ i := by positivity
    have h4 : 0 < (1 - p) ^ (n - t) := by positivity
    calc p ^ i * p ^ (t - i) * (1 - p) ^ (n - t)
        = p ^ i * (p ^ (t - i) * (1 - p) ^ (n - t)) := by ring
      _ ≤ p ^ i * ((1 - p) ^ (t - i) * (1 - p) ^ (n - t)) := by gcongr
  have hsum1 : (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i))) = 1 := by
    have := (add_pow p (1 - p) n).symm
    rw [show p + (1 - p) = 1 by ring, one_pow] at this
    exact Eq.trans (Finset.sum_congr rfl fun i _ => by ring) this
  have hsub : range (t + 1) ⊆ range (n + 1) := range_subset_range.2 (by omega) 
  have hS : (∑ i ∈ range (t + 1), (n.choose i : ℝ)) * q ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ range (t + 1), (n.choose i : ℝ) * q
        ≤ ∑ i ∈ range (t + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by
            have : 0 ≤ p ^ i := by positivity
            have : 0 ≤ (1 - p) ^ (n - i) := by positivity
            positivity)
      _ = 1 := hsum1
  have hinv : Real.exp ((n : ℝ) * Real.binEntropy p) = q⁻¹ := by
    rw [← hexp, ← Real.exp_neg, neg_neg]
  rw [hinv]
  have h5 := mul_le_mul_of_nonneg_right hS (inv_nonneg.2 hqpos.le)
  rwa [mul_assoc, mul_inv_cancel₀ hqpos.ne', mul_one, one_mul] at h5

end OMA.P91039

open OMA.S_mo_91039

theorem OMA.solution : type_of% @OMA.S_mo_91039.main := by
  intro n t h2
  have hpow : ∀ x : ℝ, (2 : ℝ) ^ (x / Real.log 2) = Real.exp x := by
    intro x
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have e : ((n : ℝ) * (Real.binEntropy ((t : ℝ) / n) / Real.log 2)) =
      ((n : ℝ) * Real.binEntropy ((t : ℝ) / n)) / Real.log 2 := by ring
  rw [e, hpow]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · exact OMA.P91039.key n t ht h2
