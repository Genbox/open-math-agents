import OMAStatements.S_mo_177045
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  intro m l k A h hi hd r
  have hfull : ¬ LinearIndependent ℂ (fun j : Fin l => fun i : Fin m => A i j) := by
    intro hli
    apply hd
    exact hli.comp h hi
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hsub
  apply hfull
  let P : (Fin m → ℂ) →ₗ[ℂ] (Fin l → ℂ) := LinearMap.pi (fun i => LinearMap.proj (r i))
  apply LinearIndependent.of_comp P
  change LinearIndependent ℂ (fun j : Fin l => fun i : Fin l => A (r i) j) at hsub
  have heq : (P ∘ (fun j : Fin l => fun i : Fin m => A i j)) = (fun j : Fin l => fun i : Fin l => A (r i) j) := by
    funext j i
    simp [P]
  rw [heq]
  exact hsub