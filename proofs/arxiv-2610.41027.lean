import OMAStatements.S_arxiv_2610_41027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_41027.main := by
  intro n t r hres hdiv
  have hn : Nat.gcd n (4*t) ∣ n := Nat.gcd_dvd_left _ _
  have hm : Nat.gcd n (4*t) ∣ 4*t := Nat.gcd_dvd_right _ _
  have hr : Nat.gcd n (4*t) ∣ r :=
    (Nat.dvd_add_iff_left hn).mpr (by simpa [Nat.add_comm] using dvd_trans hm hres)
  have h1 : Nat.gcd n (4*t) ∣ 1 :=
    (Nat.dvd_add_iff_left hm).mpr (by simpa [Nat.add_comm] using dvd_trans hr hdiv)
  exact Nat.dvd_one.mp h1