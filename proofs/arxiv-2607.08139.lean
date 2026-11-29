import OMAStatements.S_arxiv_2607_08139
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08139.main := by
  intro S _ x n m hn hm hx hdist
  have hstep (r : ℕ) : x^(1+r+(n-1)) = x^(1+r) := by
    have e : 1+r+(n-1) = r+n := by omega
    rw [e, pow_add, hx]
    simp [pow_succ, Nat.add_comm]
  have hperiod (r q : ℕ) : x^(1+r+(n-1)*q) = x^(1+r) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have e : 1+r+(n-1)*(q+1) = (1+r+(n-1)*q)+(n-1) := by simp [Nat.mul_succ, Nat.add_assoc]
      rw [e, pow_add, ih, ← pow_add, hstep]
  have hr : (m-1) % (n-1) < n-1 := Nat.mod_lt _ (by omega)
  have hex : x^m = x^(1+(m-1)%(n-1)) := by
    have e : m = 1+(m-1)%(n-1)+(n-1)*((m-1)/(n-1)) := by
      have h := Nat.mod_add_div (m-1) (n-1)
      omega
    calc
      x^m = x^(1+(m-1)%(n-1)+(n-1)*((m-1)/(n-1))) := congrArg (fun k => x^k) e
      _ = _ := hperiod _ _
  constructor
  · intro he
    have hp : x^(1+(m-1)%(n-1)) = x^1 := by simpa using hex.symm.trans he
    have hi := hdist (1+(m-1)%(n-1)) 1 (by omega) (by omega) (by omega) (by omega) hp
    omega
  · intro he
    rw [hex, he]
    simp