import OMAStatements.S_mo_111229

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_111229.main := by
  intro Ω _ μ f g h
  filter_upwards [h] with x hx
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto (fun n => f n x) hx).exists_norm_le
  refine ⟨C, fun n => ?_⟩
  simpa [Real.norm_eq_abs] using hC (f n x) ⟨n, rfl⟩