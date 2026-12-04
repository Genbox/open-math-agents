import OMAStatements.S_mo_423993
import Mathlib

open InnerProductSpace OMA.S_mo_423993

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hd : Real.log R - Real.log r ≠ 0 := ne_of_gt (sub_pos.mpr (Real.log_lt_log hr hR))
  constructor
  · intro z hz1 hz2
    have hz : z ≠ 0 := by
      intro he
      subst z
      simp at hz1
      linarith
    have hl : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
      analyticAt_id.harmonicAt_log_norm hz
    have hc : HarmonicAt (fun _ : ℂ => Real.log r) z := harmonicAt_const _
    have ha : HarmonicAt (fun _ : ℂ => a) z := harmonicAt_const _
    have hh := ha.add ((hl.sub hc).const_smul (c := ((b-a)/(Real.log R-Real.log r))))
    have he : OMA.S_mo_423993.solution r R a b = (fun _ : ℂ => a) + ((b-a)/(Real.log R-Real.log r)) • ((fun z : ℂ => Real.log ‖z‖) - fun _ => Real.log r) := by
      funext w
      simp [OMA.S_mo_423993.solution, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact hh
  constructor
  · intro z hz
    change a + ((b-a)/(Real.log R-Real.log r)) * (Real.log ‖z‖ - Real.log r) = a
    rw [hz]
    ring
  · intro z hz
    change a + ((b-a)/(Real.log R-Real.log r)) * (Real.log ‖z‖ - Real.log r) = b
    rw [hz]
    field_simp
    <;> ring