import OMAStatements.S_mo_282789

theorem OMA.solution : type_of% @OMA.S_mo_282789.main := by
  intro n k r E hu hr
  have hv (v : Fin n) : (∑ e ∈ E, if v ∈ e then (1 : ℕ) else 0) = r := by
    simpa [Finset.sum_filter] using hr v
  have he (e : Finset (Fin n)) : (∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0) = e.card := by
    simp [Finset.sum_filter]
  have h : n * r = E.card * k := by
    calc
      n * r = ∑ v : Fin n, ∑ e ∈ E, if v ∈ e then (1 : ℕ) else 0 := by simp [hv]
      _ = ∑ e ∈ E, ∑ v : Fin n, if v ∈ e then (1 : ℕ) else 0 := by rw [Finset.sum_comm]
      _ = ∑ e ∈ E, e.card := by simp only [he]
      _ = ∑ e ∈ E, k := Finset.sum_congr rfl (fun e hE => hu e hE)
      _ = E.card * k := by simp
  exact ⟨h, by rw [h]; exact dvd_mul_left k E.card⟩