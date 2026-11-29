import OMAStatements.S_mo_415671
import Mathlib

open OMA.S_mo_415671

theorem OMA.solution : type_of% @OMA.S_mo_415671.main := by
  constructor
  · rintro ⟨f, hf, hc⟩
    have hd : (Nat.divisors 36) = {1, 2, 3, 4, 6, 9, 12, 18, 36} := by decide +kernel
    have hcard : (Nat.divisors 36).card = 9 := by rw [hd]; rfl
    set E : Finset ℕ := {2, 4, 6, 12, 18, 36} with hE
    have hEs : E ⊆ Nat.divisors 36 := by rw [hd]; decide
    have hmaps : ∀ d ∈ E, f d ∈ ({1, 3, 5, 7, 9} : Finset ℕ) := by
      intro d hdE
      have h1 : f d ∈ Finset.Icc 1 9 := by
        have := hf.mapsTo (show d ∈ ((Nat.divisors 36 : Finset ℕ) : Set ℕ) from hEs hdE)
        simpa [hcard] using this
      have h2 := hc d (hEs hdE)
      simp only [hE, Finset.mem_insert, Finset.mem_singleton] at hdE
      simp only [Finset.mem_Icc] at h1
      have h3 : ¬ 2 ∣ f d := by
        intro h
        have : 2 ∣ Nat.gcd d (f d) := Nat.dvd_gcd (by rcases hdE with h | h | h | h | h | h <;> subst h <;> norm_num) h
        rw [h2] at this
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hinj : Set.InjOn f (E : Set ℕ) :=
      hf.injOn.mono (by exact_mod_cast hEs)
    have := Finset.card_le_card_of_injOn f (fun d hd => hmaps d hd) hinj
    have h6 : E.card = 6 := by rw [hE]; rfl
    simp at this
    omega
  · refine ⟨fun d => if d = 1 then 6 else if d = 2 then 3 else if d = 3 then 8 else if d = 6 then 7
      else if d = 9 then 4 else if d = 18 then 5 else if d = 27 then 2 else 1, ?_, ?_⟩
    · have hd : (Nat.divisors 54) = {1, 2, 3, 6, 9, 18, 27, 54} := by decide +kernel
      have hcard : (Nat.divisors 54).card = 8 := by rw [hd]; rfl
      rw [hcard, hd]
      refine ⟨?_, ?_, ?_⟩
      · intro d hd'
        simp at hd'
        rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · intro a ha b hb hab
        simp at ha hb
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hab ⊢
      · intro y hy
        simp at hy
        rcases hy with ⟨h1, h2⟩
        interval_cases y
        · exact ⟨54, by simp⟩
        · exact ⟨27, by simp⟩
        · exact ⟨2, by simp⟩
        · exact ⟨9, by simp⟩
        · exact ⟨18, by simp⟩
        · exact ⟨1, by simp⟩
        · exact ⟨6, by simp⟩
        · exact ⟨3, by simp⟩
    · intro d hd
      have hd' : (Nat.divisors 54) = {1, 2, 3, 6, 9, 18, 27, 54} := by decide +kernel
      rw [hd'] at hd
      simp at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
