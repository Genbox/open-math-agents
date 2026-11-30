import OMAStatements.S_mo_179214
import Mathlib

open scoped BigOperators
open OMA.S_mo_179214

theorem OMA.solution : type_of% @OMA.S_mo_179214.main := by
  intro K E F _ _ _ _ _ B
  intro separates
  have injiff : ∀ {E' F' : Type} [AddCommGroup E'] [Module K E'] [AddCommGroup F'] [Module K F']
      (C : E' →ₗ[K] F' →ₗ[K] K),
      Function.Injective C ↔ ∀ x : E', x ≠ 0 → ∃ y : F', C x y ≠ 0 := by
    intro E' F' _ _ _ _ C
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h x hx
      by_contra hcon
      push Not at hcon
      exact hx (h x (LinearMap.ext hcon))
    · intro h x hx
      by_contra hne
      obtain ⟨y, hy⟩ := h x hne
      exact hy (by rw [hx]; rfl)
  have t2iff : ∀ [TopologicalSpace K] [T2Space K] {E' F' : Type} [AddCommGroup E'] [Module K E']
      [AddCommGroup F'] [Module K F'] (C : E' →ₗ[K] F' →ₗ[K] K),
      T2Space (WeakBilin C) ↔ Function.Injective C := by
    intro _ _ E' F' _ _ _ _ C
    constructor
    · intro h x y hxy
      have hind : Topology.IsInducing (fun (x : WeakBilin C) y => C x y) := ⟨rfl⟩
      let x' : WeakBilin C := x
      let y' : WeakBilin C := y
      have hxy' : (fun z => C x z) = fun z => C y z := by rw [hxy]
      have : Inseparable x' y' := hind.inseparable_iff.1 (by
        show Inseparable (fun z => C x z) (fun z => C y z)
        rw [hxy'])
      exact this.eq
    · intro h
      exact (WeakBilin.isEmbedding h).t2Space
  have e1 : (∀ x : E, x ≠ 0 → ∃ y : F, B x y ≠ 0) ↔ Function.Injective B := (injiff B).symm
  have e2 : (∀ y : F, y ≠ 0 → ∃ x : E, B x y ≠ 0) ↔ Function.Injective B.flip :=
    (injiff B.flip).symm
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · by_contra hne
        obtain ⟨y, hy⟩ := h1 x hne
        exact hy (hx y)
      · by_contra hne
        obtain ⟨x, hx⟩ := h2 y hne
        exact hx (hy x)
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · by_contra hcon
        push Not at hcon
        exact hx (h1 x hcon)
      · by_contra hcon
        push Not at hcon
        exact hy (h2 y hcon)
  · intro _ _
    rw [t2iff B, t2iff B.flip, ← e1, ← e2]
