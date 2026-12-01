import OMAStatements.S_mo_209900

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hd hp hu
  have hd' : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 (0 : ℝ),
      HasDerivAt (F z.1) (D z.1 z.2) z.2 :=
    Filter.Eventually.of_forall (fun z => hd z.1 z.2)
  have hp' : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), Tendsto (fun n => F n x) atTop (𝓝 |x|) :=
    Filter.Eventually.of_forall hp
  have h := hasDerivAt_of_tendstoUniformlyOnFilter hu hd' hp'
  exact not_differentiableAt_abs_zero h.differentiableAt