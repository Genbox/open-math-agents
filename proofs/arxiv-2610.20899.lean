import OMAStatements.S_arxiv_2610_20899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20899.main := by
  intro a b i j ha hb hi hj h
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_left a b
  have hg : Nat.gcd a b * (b / Nat.gcd a b) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hd : b ∣ (b / Nat.gcd a b) * a := by
    refine ⟨t, ?_⟩
    calc
      (b / Nat.gcd a b) * a = (b / Nat.gcd a b) * (Nat.gcd a b * t) := congrArg ((b / Nat.gcd a b) * ·) ht
      _ = (Nat.gcd a b * (b / Nat.gcd a b)) * t := by ac_rfl
      _ = b * t := by rw [hg]
  have hm : Nat.ModEq (b / Nat.gcd a b) i j := h
  exact (hm.mul_right' a).of_dvd hd