import OMAStatements.S_mo_176222

open OMA.S_mo_176222

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have hc (n : ℕ) : rowCount n = 1 := by
    classical
    letI : Unique {f : Fin n → Fin n // StrictMono f} :=
      ⟨⟨id, strictMono_id⟩, fun f => Subtype.ext f.property.eq_id⟩
    simp [rowCount]
  refine ⟨hc, ?_⟩
  intro q hq
  simpa [hc, one_div] using (tsum_geometric_of_norm_lt_one hq)