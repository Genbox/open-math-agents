import OMAStatements.S_arxiv_2610_33786
import Mathlib

/-!
Proof: group the sums over `ι` by the value of `g` (`Finset.sum_fiberwise`).  On a cell of positive
mass, `P_k * (S / P_k) = S`; on a cell of zero mass all weights vanish (they are nonnegative), so
both cell sums vanish too.  Hence `∑_k P_k * condMean k = E[X]` and
`∑_k P_k * condGap k = E[f(X)] - ∑_k P_k * f (condMean k)`, and the claim is linear arithmetic.
-/

namespace OMA.P_arxiv_2610_33786

open Finset OMA.S_arxiv_2610_33786

lemma cell_mul {ι κ : Type} [Fintype ι] [DecidableEq κ] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (g : ι → κ) (h : ι → ℝ) (k : κ) :
    cellMass p g k * ((∑ i ∈ univ.filter (fun i => g i = k), p i * h i) / cellMass p g k)
      = ∑ i ∈ univ.filter (fun i => g i = k), p i * h i := by
  by_cases h0 : cellMass p g k = 0
  · have hz : ∀ i ∈ univ.filter (fun i => g i = k), p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).1 h0
    have : ∑ i ∈ univ.filter (fun i => g i = k), p i * h i = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_mul])
    rw [this, h0]; simp
  · field_simp

lemma fiber_sum {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (g : ι → κ) (h : ι → ℝ) :
    ∑ k, ∑ i ∈ univ.filter (fun i => g i = k), h i = ∑ i, h i :=
  Finset.sum_fiberwise univ g h

lemma main_proof : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ι → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    ∀ (g : ι → κ) (f : ℝ → ℝ) (x : ι → ℝ),
      jensenGap p f x =
        ∑ k, cellMass p g k * condGap p g f x k
          + (∑ k, cellMass p g k * f (condMean p g x k)
              - f (∑ k, cellMass p g k * condMean p g x k)) := by
  intro ι κ _ _ _ p hp _ g f x
  have h1 : ∑ k, cellMass p g k * condMean p g x k = ∑ i, p i * x i := by
    rw [← fiber_sum g (fun i => p i * x i)]
    exact Finset.sum_congr rfl (fun k _ => cell_mul p hp g x k)
  have h2 : ∑ k, cellMass p g k * condGap p g f x k
      = ∑ i, p i * f (x i) - ∑ k, cellMass p g k * f (condMean p g x k) := by
    rw [← fiber_sum g (fun i => p i * f (x i)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold condGap
    rw [mul_sub, cell_mul p hp g (fun i => f (x i)) k]
  unfold jensenGap
  rw [h1, h2]
  ring

end OMA.P_arxiv_2610_33786

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33786.main :=
  OMA.P_arxiv_2610_33786.main_proof
