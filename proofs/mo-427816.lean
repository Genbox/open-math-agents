import OMAStatements.S_mo_427816
import Mathlib

open OMA.S_mo_427816 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_427816.main := by
  intro K inst charzero p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P+Q, by simp [hP, hQ]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n+1) (a / (n+1 : K)), ?_⟩
    rw [Polynomial.derivative_monomial_succ]
    congr 1
    have hn : (n+1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp