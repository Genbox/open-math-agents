import OMAStatements.S_oeis_a182590

open OMA.S_oeis_a182590

theorem OMA.solution : type_of% @OMA.S_oeis_a182590.main := by
  intro p hp
  have hp2 := hp.two_le
  have hpow : 1 < (2 : ℕ)^p := one_lt_pow₀ (by decide) hp.ne_zero
  unfold a
  congr 1
  apply Finset.filter_true_of_mem
  intro q hq
  have hq' := (Nat.mem_primeFactors.mp hq)
  have hqp : q.Prime := hq'.1
  letI : Fact (Nat.Prime q) := ⟨hqp⟩
  have hz : (2 : ZMod q)^p = 1 := by
    have h := (CharP.cast_eq_zero_iff (ZMod q) q (2^p-1)).2 hq'.2.1
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have h₂ : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hz
    exact zero_ne_one hz
  have hnot : orderOf (2 : ZMod q) ≠ 1 := by
    intro h
    have he := pow_orderOf_eq_one (2 : ZMod q)
    rw [h, pow_one] at he
    have he' : (1 : ZMod q) = 0 := by linear_combination he
    exact one_ne_zero he'
  have ho : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hz) with h | h
    · exact False.elim (hnot h)
    · exact h
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h₂)