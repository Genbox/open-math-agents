import OMAStatements.S_mo_282000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K inst a b c d
  constructor
  · intro h
    by_cases ha : a=0
    · by_cases hb : b=0
      · refine ⟨0,1,c,d, ?_, ?_, ?_, ?_⟩ <;> simp [ha,hb]
      · have hbc : b*c=0 := by simpa [ha] using h.symm
        have hc : c=0 := (mul_eq_zero.mp hbc).resolve_left hb
        refine ⟨b,d,0,1, ?_, ?_, ?_, ?_⟩ <;> simp [ha,hc]
    · refine ⟨a,c,1,b/a, ?_, ?_, ?_, ?_⟩
      · simp
      · field_simp
      · simp
      · field_simp; linear_combination h
  · rintro ⟨p,q,r,s,rfl,rfl,rfl,rfl⟩
    ring