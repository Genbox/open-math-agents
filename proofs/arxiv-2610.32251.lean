import OMAStatements.S_arxiv_2610_32251
import Mathlib

open Finset OMA.S_arxiv_2610_32251

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_32251.main := by
  intro n k hk0 hklt
  have hk : k ≤ n := le_of_lt hklt
  have h : ∀ m, admissible n k m ↔ admissible n (n-k) m := by
    intro m
    constructor
    · rintro ⟨S, hcard, hsep⟩
      refine ⟨fun i => (S i)ᶜ, ?_, ?_⟩
      · intro i
        simpa [hcard i] using (Finset.card_compl (S i))
      · intro x y hxy
        obtain ⟨i, hi⟩ := hsep x y hxy
        refine ⟨i, ?_⟩
        simp only [Finset.mem_compl]
        tauto
    · rintro ⟨S, hcard, hsep⟩
      refine ⟨fun i => (S i)ᶜ, ?_, ?_⟩
      · intro i
        change ((S i)ᶜ).card = k
        have h := Finset.card_compl (S i)
        simp only [Fintype.card_fin, hcard i] at h
        omega
      · intro x y hxy
        obtain ⟨i, hi⟩ := hsep x y hxy
        refine ⟨i, ?_⟩
        simp only [Finset.mem_compl]
        tauto
  unfold minSamples
  congr 1
  ext m
  exact h m