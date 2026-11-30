import OMAStatements.S_mo_186004

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_186004.main := by
  intro Ω _ μ _ Z δ ε hI hZ hmean hε0 hε1
  have hp : 0 < 1-ε^2 := by nlinarith
  have hn : 0 ≤ᵐ[μ] (fun ω => 1-Z ω) := hZ.mono (fun ω h => sub_nonneg.mpr h)
  have hi : Integrable (fun ω => 1-Z ω) μ := (integrable_const 1).sub hI
  have hm : (∫ ω, (1-Z ω) ∂μ) = δ := by
    rw [integral_sub (integrable_const 1) hI, hmean]
    simp
  have hmark := mul_meas_ge_le_integral_of_nonneg hn hi (1-ε^2)
  rw [hm] at hmark
  have he : {ω | 1-ε^2 ≤ 1-Z ω} = {ω | Z ω ≤ ε^2} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [he] at hmark
  exact (le_div_iff₀ hp).2 (by nlinarith [hmark])