import OMAStatements.S_arxiv_2611_29521
import Mathlib

open scoped BigOperators
open Finset OMA.S_arxiv_2611_29521

private theorem twice_indicator {z s : ℤ} (hz : z = 0 ∨ sign z) (hs : sign s) :
    2 * (if z = s then (1 : ℤ) else 0) = z^2 + s*z := by
  rcases hs with rfl | rfl <;> rcases hz with rfl | (rfl | rfl) <;> norm_num

private theorem reflect_sum (N : ℕ) (F : ℕ → ℤ) :
    (∑ a ∈ Ico 1 N, F (N-a)) = ∑ a ∈ Ico 1 N, F a := by
  refine Finset.sum_bij' (fun a _ => N-a) (fun a _ => N-a) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have h := mem_Ico.mp ha
    exact mem_Ico.mpr (by omega)
  · intro a ha
    have h := mem_Ico.mp ha
    exact mem_Ico.mpr (by omega)
  · intro a ha
    have h := mem_Ico.mp ha
    omega
  · intro a ha
    have h := mem_Ico.mp ha
    omega
  · intro a _
    rfl

private theorem signed_identity (N : ℕ) (s t : ℤ) (hs : sign s) (ht : sign t)
    (g w : ℕ → ℤ) (hg : ∀ a, g a = 0 ∨ sign (g a)) (hw : ∀ a, (g a)^2 = w a) :
    4 * (repCount g N s t : ℤ) = (∑ a ∈ Ico 1 N, w a * w (N-a)) +
        (s+t) * (∑ a ∈ Ico 1 N, g a * w (N-a)) + s*t*reflection g N := by
  have hpoint (a : ℕ) :
      4 * (if g a = s ∧ g (N-a) = t then (1:ℤ) else 0) =
      (w a + s*g a)*(w (N-a) + t*g (N-a)) := by
    rw [← hw a, ← hw (N-a), ← twice_indicator (hg a) hs, ← twice_indicator (hg (N-a)) ht]
    by_cases h₁ : g a = s <;> by_cases h₂ : g (N-a) = t <;> simp [h₁,h₂]
  have hcross : (∑ a ∈ Ico 1 N, w a * g (N-a)) = ∑ a ∈ Ico 1 N, g a * w (N-a) := by
    rw [← reflect_sum N (fun a => g a * w (N-a))]
    apply Finset.sum_congr rfl
    intro a ha
    have h := mem_Ico.mp ha
    simp only [show N-(N-a)=a by omega, mul_comm]
  have hcount : (repCount g N s t : ℤ) =
      ∑ a ∈ Ico 1 N, if g a = s ∧ g (N-a) = t then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [repCount]
  rw [hcount, Finset.mul_sum]
  simp_rw [hpoint]
  simp only [add_mul,mul_add,Finset.sum_add_distrib,reflection,Finset.mul_sum]
  calc
    _ = (∑ a ∈ Ico 1 N, w a * w (N-a)) +
          t*(∑ a ∈ Ico 1 N, w a*g (N-a)) + s*(∑ a ∈ Ico 1 N, g a*w (N-a)) +
          (s*t)*(∑ a ∈ Ico 1 N, g a*g (N-a)) := by
      simp only [Finset.mul_sum]
      have h₁ : (∑ a ∈ Ico 1 N, w a * (t * g (N - a))) =
          ∑ a ∈ Ico 1 N, t * (w a*g (N-a)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h₂ : (∑ a ∈ Ico 1 N, s * g a * w (N-a)) =
          ∑ a ∈ Ico 1 N, s * (g a*w (N-a)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      have h₃ : (∑ a ∈ Ico 1 N, s * g a * (t * g (N-a))) =
          ∑ a ∈ Ico 1 N, (s*t) * (g a*g (N-a)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rw [h₁,h₂,h₃]
      ring
    _ = _ := by
      rw [hcross, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [← add_mul, ← Finset.mul_sum]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29521.main := by
  intro N s t hs ht
  constructor
  · intro f hf
    have hw (a : ℕ) : (f a)^2 = 1 := by rcases hf a with h | h <;> norm_num [h]
    simpa [Nat.card_Ico] using signed_identity N s t hs ht f (fun _ => 1)
      (fun a => Or.inr (hf a)) hw
  · intro g hg hw
    exact signed_identity N s t hs ht g squarefreeWeight hg hw