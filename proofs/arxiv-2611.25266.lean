import OMAStatements.S_arxiv_2611_25266
import Mathlib

open Polynomial OMA.S_arxiv_2611_25266

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25266.main := by
  intro k
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    simpa only [Polynomial.C_ofNat, map_zero] using congrArg (Polynomial.C : ZMod 2 →+* Polynomial (ZMod 2)) h
  induction k using Nat.twoStepInduction with
  | zero => simp only [fibPoly, one_comp, pow_one]; ring_nf; simp [h2]
  | one => simp only [fibPoly, one_comp]; ring_nf; simp [h2]
  | more n ih0 ih1 =>
    simp only [fibPoly, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp]
    rw [ih1, ih0]
    simp only [Nat.add_assoc, Nat.reduceAdd, pow_succ]
    ring_nf
    simp [h2]