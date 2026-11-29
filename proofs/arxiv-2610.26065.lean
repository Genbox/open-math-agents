import OMAStatements.S_arxiv_2610_26065
import Mathlib
open OMA.S_arxiv_2610_26065

private lemma jacob_odd (n : ℕ) : Odd (jacob (n+1)) := by
  induction n with
  | zero => simp [jacob]
  | succ n ih =>
    change Odd (jacob (n+1) + 2*jacob n)
    have h := Nat.odd_iff.mp ih
    apply Nat.odd_iff.mpr
    omega

private lemma jacob_adj (n : ℕ) : Nat.Coprime (jacob (n+1)) (jacob (n+2)) := by
  induction n with
  | zero => simp [jacob]
  | succ n ih =>
    have ho : Nat.Coprime (jacob (n+2)) 2 := Nat.coprime_two_right.mpr (jacob_odd (n+1))
    have hc := ho.mul_right ih.symm
    change Nat.Coprime (jacob (n+2)) (jacob (n+2) + 2*jacob (n+1))
    have ht := (Nat.coprime_add_self_right (m := jacob (n+2)) (n := 2*jacob (n+1))).mpr hc
    simpa only [add_comm (2*jacob (n+1)) (jacob (n+2))] using ht

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_26065.main := by
  intro n
  refine ⟨jacob_adj n, ?_⟩
  change Nat.Coprime (jacob (n+1)) (jacob (n+2) + 2*jacob (n+1))
  exact (Nat.coprime_add_mul_right_right _ _ _).mpr (jacob_adj n)