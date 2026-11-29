import OMAStatements.S_mo_316312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316312.main := by
  intro n α w hw h0 h1 t
  have ht0 : 0 < t := lt_min one_pos (div_pos h0 (mul_pos (by linarith) (by linarith)))
  have ht1 : t ≤ 1 := min_le_left _ _
  clear_value t
  have hw0 : 0 < w := by linarith
  have hp : 0 < t ^ (α * n) := Real.rpow_pos_of_pos ht0 _
  rw [le_div_iff₀ hp]
  have key : ∀ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
      (n.choose i : ℝ) * w ^ i * t ^ (α * n) ≤ (n.choose i : ℝ) * (w * t) ^ i := by
    intro i hi
    have hi' : (i : ℝ) ≤ α * n := (Finset.mem_filter.1 hi).2
    have h2 : t ^ (α * n) ≤ t ^ (i : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hi'
    rw [Real.rpow_natCast] at h2
    rw [mul_pow]
    have : (0:ℝ) ≤ (n.choose i : ℝ) * w ^ i := by positivity
    calc (n.choose i : ℝ) * w ^ i * t ^ (α * n) ≤ (n.choose i : ℝ) * w ^ i * t ^ i :=
          mul_le_mul_of_nonneg_left h2 this
      _ = _ := by ring
  calc (∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
        (n.choose i : ℝ) * w ^ i) * t ^ (α * n)
      = ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
        (n.choose i : ℝ) * w ^ i * t ^ (α * n) := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
        (n.choose i : ℝ) * (w * t) ^ i := Finset.sum_le_sum key
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (w * t) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => by positivity)
    _ = (1 + w * t) ^ n := by
        rw [show (1 + w * t) = w * t + 1 from add_comm _ _, add_pow]; refine Finset.sum_congr rfl fun i _ => ?_; simp [mul_comm]
