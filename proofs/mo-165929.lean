import OMAStatements.S_mo_165929

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_165929.main := by
  intro E _ _ φ x hx
  refine ⟨?_, ?_, by simp⟩
  · have h := ((continuous_id.smul continuous_const).continuousAt :
      ContinuousAt (fun t : ℝ => t • φ) 0)
    change Tendsto (fun t : ℝ => t • φ) (𝓝 0) (𝓝 ((0 : ℝ) • φ)) at h
    simpa using h
  · intro t ht
    simpa using mul_ne_zero (ne_of_gt ht) hx