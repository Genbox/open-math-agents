import OMAStatements.S_arxiv_2610_00765
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_00765.main := by
  intro u v h
  have hp : Nat.Coprime (u^2) (v^2) := (h.pow_left 2).pow_right 2
  have h1 : Nat.Coprime (u^2 + v^2) u := by
    apply (Nat.coprime_pow_right_iff (n := 2) (by decide) _ _).mp
    simpa only [add_comm] using (Nat.coprime_add_self_left.mpr hp.symm)
  have h2 : Nat.Coprime (u^2 + v^2) v := by
    apply (Nat.coprime_pow_right_iff (n := 2) (by decide) _ _).mp
    exact Nat.coprime_add_self_left.mpr hp
  exact h1.mul_right h2