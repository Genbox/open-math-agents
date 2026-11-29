import OMAStatements.S_mo_301691

open OMA.S_mo_301691

private theorem iterateBackward {R : Type} (n : ℕ) (x : ℕ → R) (k : ℕ) :
    (backward^[n]) x k = x (k+n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa [backward, Nat.add_assoc, Nat.add_comm 1 n] using ih (k+1)

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  refine ⟨fun x => rfl, ?_⟩
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  refine ⟨N+1, by omega, ?_⟩
  intro n hn x
  funext k
  rw [iterateBackward]
  have h : k + n ∉ s := by
    intro h
    have he := Finset.mem_range.mp (hN h)
    omega
  simp [projection, h]