import OMAStatements.S_mo_63949

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hx
  have hfirst : ∀ z : ℝ, p < z → deriv (fun t : ℝ => |t-p|) z = 1 := by
    intro z hz
    have he : (fun t : ℝ => |t-p|) =ᶠ[𝓝 z] (fun t : ℝ => t-p) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz] with t ht
      exact abs_of_pos (sub_pos.mpr ht)
    rw [he.deriv_eq]
    simp
  refine ⟨hfirst x hx, ?_⟩
  have he : deriv (fun z : ℝ => |z-p|) =ᶠ[𝓝 x] (fun _ : ℝ => 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with z hz
    exact hfirst z hz
  rw [he.deriv_eq]
  simp