import OMAStatements.S_mo_193957
open Equiv

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g hg htop
  have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg
  let H : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {x | x = 1 ∨ x = g}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hg]
      inv_mem' := by
        intro a ha
        rcases ha with rfl | rfl <;> simp [hgi] }
  have hle : Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) ≤ H := by
    apply (Subgroup.closure_le H).2
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    exact Or.inr rfl
  have h1 : Equiv.swap (0 : Fin 3) 1 ∈ H := hle (by rw [htop]; trivial)
  have h2 : Equiv.swap (1 : Fin 3) 2 ∈ H := hle (by rw [htop]; trivial)
  change Equiv.swap (0 : Fin 3) 1 = 1 ∨ Equiv.swap (0 : Fin 3) 1 = g at h1
  change Equiv.swap (1 : Fin 3) 2 = 1 ∨ Equiv.swap (1 : Fin 3) 2 = g at h2
  have h10 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have h20 : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
  have hd : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap (1 : Fin 3) 2 := by decide
  exact hd ((h1.resolve_left h10).trans (h2.resolve_left h20).symm)