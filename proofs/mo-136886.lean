import OMAStatements.S_mo_136886

open OMA.S_mo_136886

theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  constructor
  · intro h
    constructor
    · intro p hp hpa
      exact h p hp (dvd_mul_of_dvd_left hpa b)
    · intro p hp hpb
      exact h p hp (dvd_mul_of_dvd_right hpb a)
  · rintro ⟨ha, hb⟩ p hp hprod
    rcases hp.dvd_mul.mp hprod with hpa | hpb
    · exact ha p hp hpa
    · exact hb p hp hpb