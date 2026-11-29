import OMAStatements.S_arxiv_2610_31696
import Mathlib

open Finset OMA.S_arxiv_2610_31696

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31696.main := by
  intro v k b d B hB hd hlt
  classical
  have hsum : (∑ x : Fin v, degree B x) = b * k := by
    unfold degree
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp [hB]
  by_contra h
  have hpoint : ∀ x, d + 1 ≤ degree B x := by
    intro x
    have := hd x
    have : degree B x ≠ d := fun heq => h ⟨x, heq⟩
    omega
  have hsumlow : v * (d + 1) ≤ ∑ x : Fin v, degree B x := by
    calc
      v * (d + 1) = ∑ _x : Fin v, (d + 1) := by simp
      _ ≤ ∑ x : Fin v, degree B x := Finset.sum_le_sum (by intro x hx; exact hpoint x)
  omega