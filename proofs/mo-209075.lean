import OMAStatements.S_mo_209075

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    convert (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
      ((hasDerivAt_id t).neg.exp)).div_const 2 using 1
    all_goals try rfl
    all_goals simp only [Pi.neg_apply, id_eq]
    all_goals ring
  · simp
  · intro t
    simp [Real.sin_add, Real.cos_add]
  · norm_num
  · have h : Tendsto (fun t : ℝ => Real.exp (-t) / 2) atTop (𝓝 0) := by
      have he : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using he.div_const 2
    convert h using 1 <;> ext t <;> ring