import OMAStatements.S_mo_144206
open OMA.S_mo_144206 TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have heps (x : A) : eps*x = TrivSqZeroExt.inr x.fst := by
    ext <;> simp [eps, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]
  constructor
  · intro h
    have hh := congrArg TrivSqZeroExt.snd h
    norm_num [eps] at hh
  constructor
  · rw [heps]; simp [eps]
  constructor
  · intro x
    constructor
    · intro h
      have hfst : x.fst = 0 := by
        have hh := congrArg TrivSqZeroExt.snd h
        simpa [heps] using hh
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      rw [heps]
      ext <;> simp [hfst]
    · rintro ⟨y,rfl⟩
      rw [← mul_assoc]
      have hzero : eps*eps=0 := by rw [heps]; simp [eps]
      simp [hzero]
  · intro x hx h
    have hh := congrArg TrivSqZeroExt.snd h
    simp [heps, hx] at hh