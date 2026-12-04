import OMAStatements.S_mo_403021

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C hb hc
  have hall : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ C := ae_all_iff.mpr hb
  filter_upwards [hall, hc] with x hx hlim
  exact le_of_tendsto hlim.abs (Filter.Eventually.of_forall hx)