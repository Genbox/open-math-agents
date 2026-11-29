import OMAStatements.S_arxiv_2611_02054
import Mathlib
open OMA.S_arxiv_2611_02054

private lemma bezout (n : ℕ) : ∃ a b : ℤ, a*lucasBal n + b*lucasBal (n+1) = 1 := by
  induction n with
  | zero => exact ⟨1, 0, by norm_num [lucasBal]⟩
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨b+6*a,-a, ?_⟩
    change (b+6*a)*lucasBal (n+1) + (-a)*(6*lucasBal (n+1)-lucasBal n) = 1
    nlinarith [h]

private lemma determinant (n : ℕ) : lucasBal n * lucasBal (n+2) - lucasBal (n+1)^2 = 8 := by
  induction n with
  | zero => norm_num [lucasBal]
  | succ n ih =>
    change lucasBal (n+1)*(6*lucasBal (n+2)-lucasBal (n+1)) - lucasBal (n+2)^2 = 8
    have h : lucasBal (n+2) = 6*lucasBal (n+1)-lucasBal n := rfl
    linear_combination ih - lucasBal (n+2) * h

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02054.main := by
  intro n
  constructor
  · obtain ⟨a,b,hab⟩ := bezout n
    have hd1 : (Int.gcd (lucasBal n) (lucasBal (n+1)) : ℤ) ∣ lucasBal n := Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd (lucasBal n) (lucasBal (n+1)) : ℤ) ∣ lucasBal (n+1) := Int.gcd_dvd_right _ _
    have h : (Int.gcd (lucasBal n) (lucasBal (n+1)) : ℤ) ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h)
  · exact determinant n