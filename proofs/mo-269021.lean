import OMAStatements.S_mo_269021

open OMA.S_mo_269021

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  constructor
  · intro x y
    simp only [rot, Prod.fst, Prod.snd]
    ring
  · intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    constructor
    · apply Prod.ext <;> simp [rot] <;> ring
    constructor
    · ring
    · intro he
      have := congrArg Prod.snd he
      simp only [Prod.snd] at this
      nlinarith