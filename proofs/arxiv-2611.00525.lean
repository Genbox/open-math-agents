import OMAStatements.S_arxiv_2611_00525
import Mathlib

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Finset ArithmeticFunction OMA.S_arxiv_2611_00525

private theorem jordan_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (jordanTwo d : ℚ)) = (n : ℚ)^2 := by
  have h : (ζ : ArithmeticFunction ℤ) * jordanTwo = (ArithmeticFunction.pow 2 : ArithmeticFunction ℤ) := by
    rw [jordanTwo, ← mul_assoc, mul_comm (ζ : ArithmeticFunction ℤ), mul_assoc,
      coe_zeta_mul_moebius, mul_one]
  have hh := congrArg (fun f : ArithmeticFunction ℤ => f n) h
  rw [coe_zeta_mul_apply, natCoe_apply, ArithmeticFunction.pow_apply] at hh
  simp at hh
  exact_mod_cast hh

private theorem mul_index_sum (N d : ℕ) (hd : 0 < d) :
    (∑ m ∈ (Icc 1 N).filter (d ∣ ·), (μ m : ℚ) / m) =
      (∑ k ∈ Icc 1 (N/d), (μ (d*k) : ℚ) / k) / d := by
  rw [Finset.sum_div]
  symm
  refine Finset.sum_bij' (fun k _ => d * k) (fun m _ => m / d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
    have hk0 : 0 < k := by omega
    have hkN' : d * k ≤ N := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hkN
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hk0, hkN'⟩, ⟨k,rfl⟩⟩
  · intro m hm
    obtain ⟨hm', hdm⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := mem_Icc.mp hm'
    refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hmN⟩
    obtain ⟨k, rfl⟩ := hdm
    rw [Nat.mul_div_cancel_left _ hd]
    exact Nat.pos_of_ne_zero (by intro h; simp [h] at hm1)
  · intro k _
    exact Nat.mul_div_cancel_left _ hd
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro k _
    rw [Nat.cast_mul, div_div, mul_comm (k : ℚ)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_00525.main := by
  intro N _
  let S := Icc 1 N
  let w : ℕ → ℚ := fun m => (μ m : ℚ) / m
  let F (d m n : ℕ) := if d ∣ m ∧ d ∣ n then (jordanTwo d : ℚ) * (w m * w n) else 0
  have hM (m n : ℕ) (hm : m ∈ S) (hn : n ∈ S) :
      w m * w n * (m.gcd n : ℚ)^2 = ∑ d ∈ S, F d m n := by
    have hm0 : 0 < m := (mem_Icc.mp hm).1
    have hg0 := Nat.gcd_pos_of_pos_left n hm0
    have hS : S.filter (fun d => d ∣ m ∧ d ∣ n) = (m.gcd n).divisors := by
      ext d
      rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, and_iff_left hg0.ne']
      refine ⟨And.right, fun hd => ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 hm0,
        (Nat.le_of_dvd hm0 hd.1).trans (mem_Icc.mp hm).2⟩, hd⟩⟩
    rw [← jordan_divisor_sum, Finset.mul_sum]
    simp only [F, ← Finset.sum_filter, hS]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hF (d : ℕ) :
      (∑ m ∈ S, ∑ n ∈ S, F d m n) =
        (jordanTwo d : ℚ) * (∑ m ∈ S.filter (d ∣ ·), w m)^2 := by
    let w' (m : ℕ) : ℚ := if d ∣ m then w m else 0
    have he (m n : ℕ) : F d m n = (jordanTwo d : ℚ) * (w' m * w' n) := by
      by_cases hm : d ∣ m <;> by_cases hn : d ∣ n <;> simp [F,w',hm,hn]
    simp_rw [he, ← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.sum_filter, pow_two]
  change (∑ m ∈ S, ∑ n ∈ S, w m * w n * (m.gcd n : ℚ)^2) = _
  calc
    _ = ∑ m ∈ S, ∑ n ∈ S, ∑ d ∈ S, F d m n := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hM m n hm hn
    _ = ∑ m ∈ S, ∑ d ∈ S, ∑ n ∈ S, F d m n :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d ∈ S, ∑ m ∈ S, ∑ n ∈ S, F d m n := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hF, mul_index_sum N d (mem_Icc.mp hd).1]
      rw [div_pow]
      ring