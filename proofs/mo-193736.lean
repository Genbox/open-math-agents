import OMAStatements.S_mo_193736
import Mathlib

open CategoryTheory
open OMA.S_mo_193736

namespace OMA.Proof_mo_193736

theorem main_proof : type_of% @OMA.S_mo_193736.main := by
  intro C _ D X Y Z geometric pr act π τ hπ hτ hfib
  obtain ⟨hπc, hπu⟩ := hπ
  obtain ⟨hτc, hτu⟩ := hτ
  obtain ⟨a, ha, -⟩ := hπu Z τ hτc
  obtain ⟨b, hb, -⟩ := hτu Y π hπc
  have hab : a ≫ b = 𝟙 Y := by
    obtain ⟨_, _, hu⟩ := hπu Y π hπc
    have h1 : a ≫ b = _ := hu _ (by simp [← Category.assoc, ha, hb])
    have h2 : 𝟙 Y = _ := hu _ (by simp)
    rw [h1, ← h2]
  have hba : b ≫ a = 𝟙 Z := by
    obtain ⟨_, _, hu⟩ := hτu Z τ hτc
    have h1 : b ≫ a = _ := hu _ (by simp [← Category.assoc, ha, hb])
    have h2 : 𝟙 Z = _ := hu _ (by simp)
    rw [h1, ← h2]
  let e : Y ≅ Z := ⟨a, b, hab, hba⟩
  refine ⟨?_, ⟨e, ha, ?_⟩⟩
  · intro T hT x y
    rw [← hfib T hT x y]
    constructor
    · intro h
      have := congrArg (· ≫ a) h
      simpa [Category.assoc, ha] using this
    · intro h
      have := congrArg (· ≫ b) h
      simpa [Category.assoc, ← Category.assoc, ← hb] using this
  · intro e' he'
    ext
    obtain ⟨_, _, hu⟩ := hπu Z τ hτc
    have h1 := hu e'.hom he'
    have h2 := hu a ha
    rw [h1, ← h2]

end OMA.Proof_mo_193736

theorem OMA.solution : type_of% @OMA.S_mo_193736.main := OMA.Proof_mo_193736.main_proof
