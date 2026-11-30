import OMAStatements.S_mo_186478
import Mathlib

universe u

open CategoryTheory CategoryTheory.Abelian TopologicalSpace
open OMA.S_mo_186478

theorem OMA.solution : type_of% @OMA.S_mo_186478.main := by
  intro X S hS
  let T := (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).obj
    (AddCommGrpCat.of (ULift ℤ))
  refine ⟨fun n => Ext.postcomp (hS.extClass : Ext S.X₃ S.X₁ 1) T (rfl : n + 1 = n + 1), ?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · intro x y hxy
    have := hS.mono_f
    have h := congrArg Ext.addEquiv₀ hxy
    rw [Sheaf.H.addEquiv₀_map, Sheaf.H.addEquiv₀_map] at h
    exact Ext.addEquiv₀.injective ((cancel_mono S.f).1 h)
  · have := Ext.covariant_sequence_exact₂' T hS n
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
  · have := Ext.covariant_sequence_exact₃' T hS n (n + 1) rfl
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
  · have := Ext.covariant_sequence_exact₁' T hS n (n + 1) rfl
    rw [ShortComplex.ab_exact_iff_function_exact] at this
    exact this
