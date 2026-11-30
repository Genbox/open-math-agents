import OMAStatements.S_mo_187194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187194.main := by
  intro ι R _
  have key : ∀ (M : OMA.S_mo_187194.RowFinite ι R) (i : ι),
      OMA.S_mo_187194.rowAction M (Finsupp.single i 1) = M i := by
    intro M i
    simp [OMA.S_mo_187194.rowAction]
  have ext : ∀ φ ψ : Module.End R (ι →₀ R),
      (∀ i, φ (Finsupp.single i 1) = ψ (Finsupp.single i 1)) → φ = ψ := by
    intro φ ψ h
    apply Finsupp.lhom_ext
    intro i r
    have : (Finsupp.single i r : ι →₀ R) = r • Finsupp.single i 1 := by simp
    rw [this, map_smul, map_smul, h]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro M N h
    funext i
    rw [← key M i, ← key N i, h]
  · intro f
    exact ⟨fun i => f (Finsupp.single i 1), ext _ _ fun i => key _ i⟩
  · intro M N
    apply ext
    intro i
    simp [key]
  · intro M N
    apply ext
    intro i
    rw [key]
    simp [key, OMA.S_mo_187194.rowProduct]
  · apply ext
    intro i
    simp [key]
