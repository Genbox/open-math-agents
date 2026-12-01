import OMAStatements.S_mo_198982

 theorem OMA.solution : type_of% @OMA.S_mo_198982.main := by
  intro w
  dsimp only
  let shift : (ℤ → Bool) → (ℤ → Bool) := fun f i => f (i+1)
  have hit : ∀ n : ℕ, (shift^[n]) w = fun i => w (i+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext i
      simp [shift, Int.natCast_succ, add_assoc, add_comm, add_left_comm]
  change (∃ n : ℕ, 0 < n ∧ (shift^[n]) w = w) ↔ _
  constructor
  · rintro ⟨n, hn, he⟩
    refine ⟨n, hn, ?_⟩
    rw [hit] at he
    exact fun i => congrFun he i
  · rintro ⟨n, hn, he⟩
    refine ⟨n, hn, ?_⟩
    rw [hit]
    funext i
    exact he i