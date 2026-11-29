import OMAStatements.S_arxiv_2611_34425
import Mathlib

open OMA.S_arxiv_2611_34425
open scoped BigOperators

private theorem orbitRep_eq_iff {α : Type} [LinearOrder α] {f : α → α}
    (hf : Function.Involutive f) {x y : α} (hy : orbitRep f y = y) :
    orbitRep f x = y ↔ x = y ∨ x = f y := by
  constructor
  · intro hx
    rcases le_total x (f x) with h | h
    · left
      simpa [orbitRep, min_eq_left h] using hx
    · right
      have hx' : f x = y := by simpa [orbitRep, min_eq_right h] using hx
      rw [← hx', hf x]
  · rintro (rfl | rfl)
    · exact hy
    · simpa [orbitRep, hf y, min_comm] using hy

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34425.main := by
  intro α _ _ f hf
  let R : Finset α := Finset.univ.image (orbitRep f)
  let A : Finset α := Finset.univ.filter fun x => f x = x
  have hsubset : A ⊆ R := by
    intro x hx
    have hx' : f x = x := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simp [orbitRep, hx']⟩
  have hfixed : ∀ y ∈ R, orbitRep f y = y := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    rcases le_total x (f x) with h | h
    · simp [orbitRep, min_eq_left h]
    · simp [orbitRep, min_eq_right h, hf x, min_eq_left h]
  have hfiber : ∀ y ∈ R, (Finset.univ.filter fun x => orbitRep f x = y).card +
      (if y ∈ A then 1 else 0) = 2 := by
    intro y hy
    have hset : (Finset.univ.filter fun x => orbitRep f x = y) = {y, f y} := by
      ext x
      simp [orbitRep_eq_iff hf (hfixed y hy)]
    rw [hset]
    by_cases h : f y = y
    · simp [A,h]
    · have hy' : y ≠ f y := Ne.symm h
      simp [A,h,hy']
  have hsum := Finset.sum_congr rfl hfiber
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  have hcount := Finset.card_eq_sum_card_image (orbitRep f) Finset.univ
  change Fintype.card α = _ at hcount
  have hA : (∑ y ∈ R, if y ∈ A then 1 else 0) = A.card := by
    rw [← Finset.sum_filter]
    have he : R.filter (· ∈ A) = A := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hy => ⟨hsubset hy, hy⟩⟩
    rw [he]
    simp
  rw [hA, ← hcount] at hsum
  change A.card = 2 * R.card - Fintype.card α ∧
    R.card = (Fintype.card α + A.card) / 2
  omega