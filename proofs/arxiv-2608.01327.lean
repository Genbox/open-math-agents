import OMAStatements.S_arxiv_2608_01327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_01327.main := by
  intro G _ _ g t h
  have ho : orderOf g = Fintype.card G := by
    apply Nat.dvd_antisymm (orderOf_dvd_card) 
    rw [← h]
    exact orderOf_pow_dvd t
  constructor
  · exact ho
  · have hp : 0 < Fintype.card G := Fintype.card_pos
    have hg : 0 < Nat.gcd (Fintype.card G) t := Nat.gcd_pos_of_pos_left t hp
    have he : Fintype.card G / Nat.gcd (Fintype.card G) t = Fintype.card G := by
      simpa [ho] using (orderOf_pow g : orderOf (g^t) = orderOf g / Nat.gcd (orderOf g) t).symm.trans h
    by_contra hc
    have hgt : 1 < Nat.gcd (Fintype.card G) t := by
      change Nat.gcd (Fintype.card G) t ≠ 1 at hc
      omega
    have := Nat.div_lt_self hp hgt
    omega