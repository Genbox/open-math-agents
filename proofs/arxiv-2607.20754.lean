import OMAStatements.S_arxiv_2607_20754
import Mathlib
open OMA.S_arxiv_2607_20754

private lemma lucas_succ (n : ℕ) : lucas (n+1) = (Nat.fib n : ℤ) + Nat.fib (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas, Nat.fib]
  | one => norm_num [lucas, Nat.fib]
  | more n ih0 ih1 =>
    change lucas (n+2) + lucas (n+1) = (Nat.fib (n+2) : ℤ) + Nat.fib (n+4)
    rw [ih1, ih0]
    have h1 : (Nat.fib (n+3) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by
      exact_mod_cast (show Nat.fib (n+1+2) = Nat.fib (n+1) + Nat.fib (n+1+1) from Nat.fib_add_two)
    have h2 : (Nat.fib (n+4) : ℤ) = Nat.fib (n+2) + Nat.fib (n+3) := by
      exact_mod_cast (show Nat.fib (n+2+2) = Nat.fib (n+2) + Nat.fib (n+2+1) from Nat.fib_add_two)
    have h3 : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by exact_mod_cast (@Nat.fib_add_two n)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega
private lemma cassini (n : ℕ) : (Nat.fib (n+2) : ℤ) * Nat.fib n - (Nat.fib (n+1) : ℤ)^2 = (-1 : ℤ)^(n+1) := by
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
    have hf : (Nat.fib (n+3) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by
      exact_mod_cast (show Nat.fib (n+1+2) = Nat.fib (n+1) + Nat.fib (n+1+1) from Nat.fib_add_two)
    have hf2 : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by exact_mod_cast (@Nat.fib_add_two n)
    simp only [Nat.add_assoc, Nat.reduceAdd, pow_succ, pow_zero, one_mul] at *
    nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_20754.main := by
  intro n
  cases n with
  | zero => norm_num [lucas, Nat.fib]
  | succ n =>
    have ha : (Nat.fib ((n+1)+(n+1)+1) : ℤ) = (Nat.fib (n+1) : ℤ)^2 + (Nat.fib (n+2) : ℤ)^2 := by
      exact_mod_cast (by simpa [pow_two] using Nat.fib_add (n+1) (n+1))
    have hi : 2*(n+1)+1 = (n+1)+(n+1)+1 := by omega
    rw [hi]
    have hc := cassini n
    have hl := lucas_succ n
    simp only [Nat.add_assoc, Nat.reduceAdd, pow_succ, pow_zero, one_mul] at *
    nlinarith