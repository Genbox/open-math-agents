import OMAStatements.S_mo_439179

open Metric

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X hX hm f hf
  letI : Fintype X := hX
  letI : MetricSpace X := hm
  letI : DiscreteTopology X := DiscreteTopology.of_finite_of_isClosed_singleton (fun _ => isClosed_singleton)
  have hex : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := by
    intro x
    have ho : IsOpen ({x} : Set X) := isOpen_discrete _
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x (by simp)
    refine ⟨r, hr, Set.Subset.antisymm hsub ?_⟩
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact Metric.mem_ball_self hr
  choose r hr using hex
  refine ⟨r, hr, ?_⟩
  apply Finset.sum_eq_zero
  intro x hx
  rw [(hr x).2, Metric.diam_singleton, Real.zero_rpow (ne_of_gt (hf x))]