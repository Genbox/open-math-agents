import OMAStatements.S_mo_232551

theorem OMA.solution : type_of% @OMA.S_mo_232551.main := by
  intro u v hu
  have hi : Isometry (fun z : ℂ => u*z+v) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [dist_eq_norm, ← mul_sub, norm_mul, hu]
  refine ⟨hi, hi.injective, ?_⟩
  have hne : u ≠ 0 := by
    intro h
    subst u
    norm_num at hu
  intro w
  refine ⟨u⁻¹*(w-v), ?_⟩
  field_simp
  ring