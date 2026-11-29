import OMAStatements.S_arxiv_2611_14481
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_14481

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14481.main := by
  intro H G _ _ _ _ q p hp hcard f hf u v
  let S (w : G) := ∑ x ∈ fibre q w, f x
  have hterm (x : H) (hx : x ∈ fibre q u) (y : H) (hy : y ∈ fibre q v) :
      f (x-y) ≤ S (u-v) := by
    have hx' : q x = u := (Finset.mem_filter.mp hx).2
    have hy' : q y = v := (Finset.mem_filter.mp hy).2
    have hmem : x-y ∈ fibre q (u-v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_sub,hx',hy']⟩
    exact Finset.single_le_sum (fun z _ => hf z) hmem
  have hsum :
      (∑ x ∈ fibre q u, ∑ y ∈ fibre q v, f x * f y * f (x-y)) ≤
        S u * S v * S (u-v) := by
    calc
      _ ≤ ∑ x ∈ fibre q u, ∑ y ∈ fibre q v, f x * f y * S (u-v) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_left (hterm x hx y hy) (mul_nonneg (hf x) (hf y))
      _ = ∑ x ∈ fibre q u, f x * S v * S (u-v) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
  simp only [foldedTriple, fibreAverage, hcard]
  change (∑ x ∈ fibre q u, ∑ y ∈ fibre q v, f x * f y * f (x-y)) / ((p : ℝ)*p) ≤
    (p : ℝ) * (S u/p) * (S v/p) * (S (u-v)/p)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  calc
    _ ≤ (S u * S v * S (u-v)) / ((p : ℝ)*p) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = _ := by field_simp [hp0.ne']