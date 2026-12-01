import OMAStatements.S_mo_231933

open OMA.S_mo_231933 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  constructor
  · norm_num [charge]
  constructor
  · intro m hm
    have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 0 < (m:ℝ)*((m:ℝ)+1) := by positivity
    have h2 : 0 < ((m:ℝ)+1)*((m:ℝ)+2) := by positivity
    have hlarge : 6 ≤ (m:ℝ)*((m:ℝ)+1) := by nlinarith
    unfold charge
    push_cast
    constructor
    · rw [sub_nonneg, div_le_one h1]
      exact hlarge
    constructor
    · have hfrac : 6/(((m:ℝ)+1)*((m:ℝ)+2)) < 6/((m:ℝ)*((m:ℝ)+1)) := by
        rw [div_lt_div_iff₀ h2 h1]
        nlinarith
      rw [show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
      linarith
    · have : 0 < 6/((m:ℝ)*((m:ℝ)+1)) := div_pos (by norm_num) h1
      linarith
  · have hm : Tendsto (fun m : ℕ => (m:ℝ)*((m:ℝ)+1)) atTop atTop := by
      apply tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ))
      · intro m
        nlinarith [sq_nonneg (m:ℝ)]
      · exact tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun m : ℕ => 6/((m:ℝ)*((m:ℝ)+1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm
    change Tendsto (fun m : ℕ => 1-6/((m:ℝ)*((m:ℝ)+1))) atTop (𝓝 1)
    simpa using (tendsto_const_nhds.sub hh)