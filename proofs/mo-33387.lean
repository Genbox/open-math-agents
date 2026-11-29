import OMAStatements.S_mo_33387
import Mathlib

open OMA.S_mo_33387

namespace OMA.P33387

lemma Ipow (m : ℕ) : Complex.I ^ m =
    if m % 4 = 0 then 1 else if m % 4 = 1 then Complex.I else if m % 4 = 2 then -1 else -Complex.I := by
  have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have : m = 4 * (m / 4) + m % 4 := (Nat.div_add_mod m 4).symm
  conv_lhs => rw [this, pow_add, pow_mul, h4, one_pow, one_mul]
  have : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : m % 4 <;> simp

end OMA.P33387

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_33387.main := by
  intro n hn
  simp only [Finset.mem_range] at hn
  interval_cases n
  · have h : zigzag 0 = 1 := by decide +kernel
    rw [h]
    simp [formula, Finset.sum_Icc_succ_top, Finset.sum_range_succ, OMA.P33387.Ipow, Complex.inv_I, Nat.choose]
    try ring_nf
    try simp [Complex.I_sq]
    try norm_num
  · have h : zigzag 1 = 1 := by decide +kernel
    rw [h]
    simp [formula, Finset.sum_Icc_succ_top, Finset.sum_range_succ, OMA.P33387.Ipow, Complex.inv_I, Nat.choose]
    try ring_nf
    try simp [Complex.I_sq]
    try norm_num
  · have h : zigzag 2 = 1 := by decide +kernel
    rw [h]
    simp [formula, Finset.sum_Icc_succ_top, Finset.sum_range_succ, OMA.P33387.Ipow, Complex.inv_I, Nat.choose]
    try ring_nf
    try simp [Complex.I_sq]
    try norm_num
  · have h : zigzag 3 = 2 := by decide +kernel
    rw [h]
    simp [formula, Finset.sum_Icc_succ_top, Finset.sum_range_succ, OMA.P33387.Ipow, Complex.inv_I, Nat.choose]
    try ring_nf
    try simp [Complex.I_sq]
    try norm_num
  · have h : zigzag 4 = 5 := by decide +kernel
    rw [h]
    simp [formula, Finset.sum_Icc_succ_top, Finset.sum_range_succ, OMA.P33387.Ipow, Complex.inv_I, Nat.choose]
    try ring_nf
    try simp [Complex.I_sq]
    try norm_num
  · have h : zigzag 5 = 16 := by decide +kernel
    rw [h]
    simp [formula, Finset.sum_Icc_succ_top, Finset.sum_range_succ, OMA.P33387.Ipow, Complex.inv_I, Nat.choose]
    try ring_nf
    try simp [Complex.I_sq]
    try norm_num
  · have h : zigzag 6 = 61 := by decide +kernel
    rw [h]
    simp [formula, Finset.sum_Icc_succ_top, Finset.sum_range_succ, OMA.P33387.Ipow, Complex.inv_I, Nat.choose]
    try ring_nf
    try simp [Complex.I_sq]
    try norm_num
