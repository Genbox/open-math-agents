import OMAStatements.S_arxiv_2603_19343
import Mathlib

open OMA.S_arxiv_2603_19343

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_19343.main := by
  intro R A _ _ _ t d x hx n
  have hx2 : x*x = algebraMap R A t * x - algebraMap R A d := by
    have h : x^2 - algebraMap R A t * x = -algebraMap R A d := eq_neg_of_add_eq_zero_left hx
    calc
      x*x = x^2 := (pow_two x).symm
      _ = (x^2 - algebraMap R A t*x) + algebraMap R A t*x := by abel
      _ = -algebraMap R A d + algebraMap R A t*x := by rw [h]
      _ = algebraMap R A t*x - algebraMap R A d := by abel
  induction n with
  | zero => simp [lucasP]
  | succ n ih =>
    rw [show n+1+1 = (n+1)+1 by omega, pow_succ, ih]
    simp only [lucasP, map_sub]
    calc
      (algebraMap R A (lucasP t d (n+1))*x - algebraMap R A (d*lucasP t d n))*x =
          algebraMap R A (lucasP t d (n+1))*(x*x) - algebraMap R A (d*lucasP t d n)*x := by noncomm_ring
      _ = algebraMap R A (t * lucasP t d (n+1)) * x -
          algebraMap R A (d * lucasP t d n) * x -
          algebraMap R A (d * lucasP t d (n+1)) := by
        rw [hx2]
        simp only [map_mul]
        have h1 := (Algebra.commutes (lucasP t d (n+1)) (algebraMap R A t))
        have h2 := (Algebra.commutes (lucasP t d (n+1)) (algebraMap R A d))
        simp only [mul_sub, ← mul_assoc]
        rw [h1, h2]
        noncomm_ring
      _ = _ := by simp only [map_mul]; noncomm_ring