import OMAStatements.S_oeis_a242076
import Mathlib

namespace OMA.S_oeis_a242076

lemma aux (m k : ℕ) (hm : 0 < m) (hdiv : (2^m+1) ∣ 2^k+1) : m ∣ k := by
  haveI : NeZero (2^m+1) := ⟨by positivity⟩
  obtain ⟨s, r, hr, hk⟩ : ∃ s r, r < m ∧ k = m * s + r :=
    ⟨k / m, k % m, Nat.mod_lt _ hm, (Nat.div_add_mod k m).symm⟩
  have h1 : (2 : ZMod (2^m+1)) ^ m = -1 := by
    have := ZMod.natCast_self (2^m+1)
    push_cast at this
    linear_combination this
  have h2 : (2 : ZMod (2^m+1)) ^ k = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    push_cast at this
    linear_combination this
  have h3 : (2 : ZMod (2^m+1)) ^ k = (-1) ^ s * 2 ^ r := by
    rw [hk, pow_add, pow_mul, h1]
  have hlt : 2 ^ r < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) hr
  rcases Nat.even_or_odd s with he | ho
  · exfalso
    rw [he.neg_one_pow, one_mul] at h3
    have h4 : (((2 ^ r + 1 : ℕ)) : ZMod (2^m+1)) = 0 := by
      push_cast; linear_combination h3.symm.trans h2
    have h5 := (ZMod.natCast_eq_zero_iff _ _).1 h4
    have := Nat.le_of_dvd (by positivity) h5
    omega
  · rw [ho.neg_one_pow] at h3
    have h4 : (((2 ^ r : ℕ)) : ZMod (2^m+1)) = ((1 : ℕ) : ZMod (2^m+1)) := by
      push_cast; linear_combination (-1 : ZMod (2^m+1)) * (h3.symm.trans h2)
    have h5 := (ZMod.natCast_eq_natCast_iff _ _ _).1 h4
    have h6 : 1 < 2 ^ m + 1 := by have : 0 < 2 ^ m := by positivity
                                  omega
    unfold Nat.ModEq at h5
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h6] at h5
    have : r = 0 := by
      by_contra hne
      have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact ⟨s, by rw [hk, this]; ring⟩

lemma key_j (k j q : ℕ) (hk : k % 4 = 2) (h : 2 ^ k + 1 = (2 ^ (2 ^ j) + 1) * q) : j = 1 := by
  rcases Nat.lt_trichotomy j 1 with h0 | h1 | h2
  · have : j = 0 := by omega
    subst this
    exfalso
    have hdv : (3 : ℕ) ∣ 2 ^ k + 1 := ⟨q, by simpa using h⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    rw [pow_mul] at hdv
    have : (2 ^ 2) ^ t % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    generalize (2 ^ 2) ^ t = z at *
    omega
  · exact h1
  · exfalso
    have hd : (2 ^ (2 ^ j) + 1) ∣ 2 ^ k + 1 := ⟨q, h⟩
    have := aux (2 ^ j) k (by positivity) hd
    have h4 : 4 ∣ 2 ^ j := by
      have : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 h2
      simpa using this
    have h5 : 4 ∣ k := h4.trans this
    omega

lemma fac (x : ℕ) (hx : 1 ≤ x) : (2 * x ^ 2 + 1 - 2 * x) * (2 * x ^ 2 + 2 * x + 1) = 4 * x ^ 4 + 1 := by
  have h : 2 * x ≤ 2 * x ^ 2 + 1 := by nlinarith
  obtain ⟨A, hA⟩ : ∃ A, 2 * x ^ 2 + 1 = A + 2 * x := ⟨2 * x ^ 2 + 1 - 2 * x, by omega⟩
  have : 2 * x ^ 2 + 1 - 2 * x = A := by omega
  rw [this]
  have : A = 2 * x ^ 2 + 1 - 2 * x := by omega
  nlinarith [hA]

end OMA.S_oeis_a242076

theorem OMA.solution : type_of% @OMA.S_oeis_a242076.main := by
  intro k
  constructor
  · rintro ⟨⟨j, q, hq, h⟩, h2, h4⟩
    have hk : k % 4 = 2 := by omega
    have hj := OMA.S_oeis_a242076.key_j k j q hk h
    subst hj
    obtain ⟨n, rfl⟩ : ∃ n, k = 4 * n + 2 := ⟨k / 4, by omega⟩
    have h5 : 5 * q = 4 * (2 ^ n) ^ 4 + 1 := by
      have : 2 ^ (4 * n + 2) = 4 * (2 ^ n) ^ 4 := by ring
      rw [this] at h
      simpa [mul_comm] using h.symm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num at h5
      subst h5
      exact absurd hq (by norm_num)
    · generalize hx : 2 ^ n = x at h5
      have hx1 : 2 ≤ x := by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      have hf := OMA.S_oeis_a242076.fac x (by omega)
      set A := 2 * x ^ 2 + 1 - 2 * x with hA
      set B := 2 * x ^ 2 + 2 * x + 1 with hB
      have hA' : A + 2 * x = 2 * x ^ 2 + 1 := by
        have : 2 * x ≤ 2 * x ^ 2 + 1 := by nlinarith
        omega
      have hAx : 5 ≤ A := by nlinarith
      have hBx : 13 ≤ B := by nlinarith
      have hdvd : q ∣ A * B := ⟨5, by rw [hf, ← h5]; ring⟩
      rcases (Nat.Prime.dvd_mul hq).1 hdvd with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso
        have : 5 * q = q * (t * B) := by rw [h5, ← hf, ht]; ring
        have h6 : 5 = t * B := by
          have := hq.pos
          nlinarith
        have : B ≤ 5 := by nlinarith [Nat.pos_of_ne_zero (show t ≠ 0 by rintro rfl; omega)]
        omega
      · have : 5 * q = q * (A * t) := by rw [h5, ← hf, ht]; ring
        have h6 : 5 = A * t := by
          have := hq.pos
          nlinarith
        have ht1 : t = 1 := by
          rcases Nat.lt_or_ge t 2 with h | h
          · rcases Nat.eq_zero_or_pos t with h0 | h0
            · subst h0; omega
            · omega
          · nlinarith
        subst ht1
        have hA5 : A = 5 := by omega
        have hx2 : x = 2 := by
          by_contra hne
          have : 3 ≤ x := by omega
          nlinarith [hA']
        have hn1 : n = 1 := by
          have : 2 ^ n = 2 ^ 1 := by rw [hx, hx2]; norm_num
          exact Nat.pow_right_injective (le_refl 2) this
        subst hn1
        norm_num
  · rintro rfl
    refine ⟨⟨1, 13, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
