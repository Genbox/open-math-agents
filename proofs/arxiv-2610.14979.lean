import OMAStatements.S_arxiv_2610_14979
import Mathlib

open Finset OMA.S_arxiv_2610_14979

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14979.main := by
  intro n k E R C hout hin
  classical
  have hx : (E.filter fun e => e.1 ∉ R).card = k * (n - R.card) := by
    have hsum : (∑ x ∈ Rᶜ, outdegree E x) = (E.filter fun e => e.1 ∉ R).card := by
      unfold outdegree
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    have h' : (∑ x ∈ Rᶜ, outdegree E x) = k * (n - R.card) := by
      calc
        (∑ x ∈ Rᶜ, outdegree E x) = ∑ _x ∈ Rᶜ, k := Finset.sum_congr rfl (by intro x hx; exact hout x hx)
        _ = k * (n - R.card) := by simp [Finset.card_compl, mul_comm]
    omega
  have hy : (E.filter fun e => e.2 ∉ C).card = k * (n - C.card) := by
    have hsum : (∑ y ∈ Cᶜ, indegree E y) = (E.filter fun e => e.2 ∉ C).card := by
      unfold indegree
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    have h' : (∑ y ∈ Cᶜ, indegree E y) = k * (n - C.card) := by
      calc
        (∑ y ∈ Cᶜ, indegree E y) = ∑ _y ∈ Cᶜ, k := Finset.sum_congr rfl (by intro y hy; exact hin y hy)
        _ = k * (n - C.card) := by simp [Finset.card_compl, mul_comm]
    omega
  have hp : (E.filter fun e => e.1 ∉ R).card + (E.filter fun e => e.2 ∉ C).card +
      arcCount E R C = E.card + arcCount E Rᶜ Cᶜ := by
    unfold arcCount
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hone : (∑ _e ∈ E, 1 : ℕ) = E.card := by simp
    rw [← hone, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    by_cases ha : e.1 ∈ R <;> by_cases hb : e.2 ∈ C <;> simp [ha, hb]
  have hr : R.card ≤ n := by simpa using Finset.card_le_univ R
  have hc : C.card ≤ n := by simpa using Finset.card_le_univ C
  have hR : k * (n - R.card) + k * R.card = k * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hr]
  have hC : k * (n - C.card) + k * C.card = k * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hc]
  nlinarith