import OMAStatements.S_arxiv_2610_00808
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_00808.main := by
  intro A B x y hA hB ha hb hx hy hya hxb
  have hdx : (Int.gcd x y : ℤ) ∣ x := Int.gcd_dvd_left x y
  have hdy : (Int.gcd x y : ℤ) ∣ y := Int.gcd_dvd_right x y
  have hda : (Int.gcd x y : ℤ) ∣ A.eval x := dvd_trans hdy hya
  have hdiff : x ∣ A.eval x - 1 := by
    simpa [ha] using Polynomial.sub_dvd_eval_sub x 0 A
  have hd1 : (Int.gcd x y : ℤ) ∣ (1 : ℤ) := by
    have h := dvd_sub hda (dvd_trans hdx hdiff)
    simpa using h
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd1)